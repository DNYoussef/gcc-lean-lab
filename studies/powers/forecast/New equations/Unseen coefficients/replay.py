"""Independent reduced binary64 evaluator; instrument both kernels on the two examples."""
import ast
import csv
import io
import math
import operator
from decimal import Decimal as D, localcontext
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import audit

HERE = Path(__file__).resolve().parent
TALLY=Counter()
OPS={"Add":operator.add,"Sub":operator.sub,"Mult":operator.mul,"Div":operator.truediv,
     "Pow":operator.pow,"exp":math.exp,"log":math.log}


def primitive(op,*args):
    TALLY[op]+=1
    return OPS[op](*args)


class Count(ast.NodeTransformer):
    def visit_BinOp(self,node):
        self.generic_visit(node)
        return ast.Call(ast.Name("primitive",ast.Load()),
                        [ast.Constant(type(node.op).__name__),node.left,node.right],[])

    def visit_AugAssign(self,node):
        if node.target.id == "calls":
            return node
        value=ast.BinOp(ast.Name(node.target.id,ast.Load()),node.op,node.value)
        return self.visit(ast.Assign([node.target],value))

    def visit_Call(self,node):
        self.generic_visit(node)
        if isinstance(node.func,ast.Attribute) and node.func.attr in ("exp","log"):
            return ast.Call(ast.Name("primitive",ast.Load()),
                            [ast.Constant(node.func.attr),*node.args],[])
        return node


def build_function(text,names,env):
    tree=ast.parse(text)
    if "reduced" in names:
        tree.body=[fn for fn in tree.body if isinstance(fn,ast.FunctionDef) and fn.name in names]
    for fn in tree.body:
        if isinstance(fn,ast.FunctionDef) and fn.name in names:
            Count().visit(fn)
    env.update(primitive=primitive)
    exec(compile(ast.fix_missing_locations(tree),"<counted>", "exec"),env)
    return env


def chart(z,p):
    return math.log(z) if p is None else z if p == 1 else z ** p


def inv(z,p,reciprocal):
    if p is not None and z<=0:
        raise ValueError("outside chart")
    return math.exp(z) if p is None else z if p == 1 else z ** reciprocal


def reduced(d,p,q,reciprocal,steps,body,time_dependent=True):
    try:
        start=chart(d["a"],p)
        h=(chart(d["b"],p)-start)/steps
        u=chart(d["y0"],q)
        for i in range(steps):
            v=start+i*h if time_dependent else 0.0
            if (time_dependent and p is not None and v<=0) or (q is not None and u<=0):
                raise ValueError("invalid stage")
            mid=u+(0.5*h)*body(v,u)
            half=start+(i+0.5)*h if time_dependent else 0.0
            if (time_dependent and p is not None and half<=0) or (q is not None and mid<=0):
                raise ValueError("invalid stage")
            u+=h*body(half,mid)
            if q is not None and u<=0:
                raise ValueError("invalid endpoint")
        result=inv(u,q,reciprocal)
        return result if math.isfinite(result) and result>0 else None
    except (ArithmeticError,ValueError):
        return None


@lru_cache(maxsize=None)
def make_body(k,m,n,t,s):
    _,_,constant,powers,logs=audit.expression(k,m,n,t,s)
    factors=[]
    if constant!=1:
        factors.append(repr(float(constant)))
    for variable,e in powers:
        factors.append(variable if e==1 else f"({variable}**({float(e)!r}))")
    if logs:
        terms=[v if e==1 else f"({float(e)!r}*{v})" for v,e in logs]
        factors.append("math.exp("+"+".join(terms)+")")
    code="def body(v,u):\n    return "+("*".join(factors) or "1.0")
    return build_function(code,{"body"},{"math":math})["body"]


def independent_ref(name, row,reference):
    def dec(key):
        f=F(row[key])
        return D(f.numerator)/D(f.denominator)
    with localcontext() as ctx:
        ctx.prec=110
        a,b,y0,m,n,k=map(dec,("a","b","y0","m","n","k"))
        area=(b/a).ln() if m==-1 else (b**(m+1)-a**(m+1))/(m+1)
        e=(y0**(1-n)+(1-n)*k*area)**(1/(1-n))
        if abs(e/D(reference)-1)>D("1e-106"):
            raise ValueError(name+" analytic reference disagrees")


def main():
    full_source=HERE.parent/"Menu/score.py"
    literal=build_function(full_source.read_text("ascii"),{"chart","inverse","derivative","evaluate"},
                           {"__name__":"counted","__file__":str(full_source)})["evaluate"]
    kernel=build_function(Path(__file__).read_text("ascii"),{"chart","inv","reduced"},
                          {"math":math})["reduced"]
    cases={r["id"]:r for r in audit.read("cases.csv")}
    refs={r["id"]:r["value"] for r in audit.read("Reference/reference.csv")}
    names={"B109","B115","B203"}
    output=io.StringIO()
    writer=csv.writer(output,lineterminator="\n")
    writer.writerow("id time state steps literal_estimate reduced_estimate literal_error_ppm reduced_error_ppm calls literal_ops literal_size reduced_ops reduced_body reduced_package added autonomous_ops".split())
    state=Counter()
    for name in names:
        independent_ref(name,cases[name],refs[name])
    for r in audit.read("Menu/menu.csv"):
        name=r["id"]
        if name not in names:
            continue
        d={k:F(cases[name][k]) for k in ("k","m","n","a","b","y0")}
        params=d["k"],d["m"],d["n"]
        data={k:float(v) for k,v in d.items()}
        ref=F(refs[name])
        t,s,h=r["time"],r["state"],int(r["steps"])
        predicted=audit.costs(*params,(t,s,h))
        TALLY.clear()
        orig,c=literal(data,t,s,h)
        orig_ops=sum(TALLY.values())
        if (None if r["valid"]=="0" else float(r["estimate"]))!=orig or c!=int(r["calls"]):
            raise ValueError("stored endpoint mismatch")
        p=None if t=="log" else float(F(t))
        q=None if s=="log" else float(F(s))
        body=make_body(*params,t,s)
        TALLY.clear()
        got=kernel(data,p,q,None if q is None else float(1/F(s)),h,body)
        ops=sum(TALLY.values())
        if (orig is not None and orig_ops!=predicted["literal"][0]) or (
                got is not None and ops!=predicted["reduced_body"][0]):
            raise ValueError(f"runtime counts disagree {name} {(t,s,h)} {orig_ops} {ops} {predicted}")
        _,_,_,powers,logs=audit.expression(*params,t,s)
        uses_time=any(v=="v" for v,e in powers+logs)
        TALLY.clear()
        optimized=kernel(data,p,q,None if q is None else float(1/F(s)),h,body,uses_time)
        optimized_ops=sum(TALLY.values())
        if optimized!=got or (got is not None and optimized_ops!=predicted["autonomous_body"][0]):
            raise ValueError("autonomous replay mismatch")
        errs=[None if v is None else abs(F(v)/ref-1)*10**6 for v in (orig,got)]
        ok=[e is not None and e<=1 for e in errs]
        if ok[0]!=ok[1]:
            raise ValueError("physical adequacy changed on "+name)
        state["replays"]+=1
        state[name,"adequate"]+=ok[0]
        if ok[0]:
            writer.writerow((name,t,s,h,repr(orig),repr(got),*map(float,errs),c,orig_ops,
                            predicted["literal"][1],ops,predicted["body"][1],
                            predicted["package"][1],predicted["reduced_added"][1],optimized_ops))
    if state["replays"]!=1200 or state["B115","adequate"]!=2 or state["B203","adequate"]!=5:
        raise ValueError("unexpected counts")
    audit.write_output(output.getvalue(),"Examples.csv")
    print("REPLAY_OK",dict(state))
    def require_strict_under_call_body():
        variants={"ordinary":{"m":(16,2)},"sqrt":{"m":(16,2)},"fast":{"m":(8,4)}}
        if "ordinary" not in audit.strict(variants,"m"):
            raise ValueError("equal-score rival")
    try:
        require_strict_under_call_body()
    except ValueError as e:
        print("FALSE_UNIQUENESS_REJECTED",e)
    else:
        raise RuntimeError("control accepted wrong result")


if __name__=="__main__":
    main()

