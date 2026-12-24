# At most seven corner-sharing pairs among five equal regular tetrahedra with no corner shared by three

Which pairs share a corner? Number the pieces 0 through 4. In the
[example](../../../studies/passages/HalfSeven.lean#L14-L37), every pair
among the first four pieces shares a corner. Piece 4 touches only piece
0. That gives six plus one. No other pair even intersects.

[Fuller.Placement.Seven.sharpLinked](SevenContacts.lean#L47-L56) gives
the upper bound and its attainment together. Count an unordered pair
once if it shares any corner. A point on a face alone does not count.
The upper bound requires five [regular tetrahedra](../../../studies/passages/HalfSolids.lean#L13-L17)
of one size with [no corner shared by three](../../../studies/passages/HalfLimit.lean#L15-L19).
Their common positive [edge parameter](../../../parts/synergetics/Synergetics/Tetravolume.lean#L40-L41)
is half the squared Euclidean edge length. It equals 1 in this example.

- [Five.atMostSeven](../../../studies/passages/HalfBound.lean#L95)
  supplies [three missing pairs](../../../studies/passages/HalfBound.lean#L12-L16)
  out of ten. [Different](../../../studies/passages/HalfLimit.lean#L92-L93)
  rules out counting a reversed pair twice. The bound requires no
  assumption that the interiors are disjoint.
- [Seven.maximum](../../../studies/passages/HalfSeven.lean#L141-L151)
  supplies the upper bound and a stronger geometric construction.
  [Each corner lies in its closed solid](../../../studies/passages/HalfSolids.lean#L32-L45).
  Thus the construction's exclusion of triple intersections implies
  the required corner condition, after ordering the three labels.
- [exactLinked](SevenContacts.lean#L34-L45) checks both directions.
  Each listed pair meets at a corner of both pieces. Unlisted pairs
  are disjoint, so cannot share a corner. The seven distinct pairs in
  increasing order are exactly the ones counted by the bound.

This establishes a maximum for the stated geometric model. The Fuller
label names the lab's study series only. This note does not attribute
the bound or the example to Fuller or to any passage of Synergetics.
It does not determine the motion or stability of a physical assembly.

## Replay from the repository root

Use the [lab setup](../../../README.md), the pinned Lean 4.28.0 toolchain
and Python 3.10 or later. Preserve the study sources and line endings.
In the repository, this page and SevenContacts.lean both live in
docs/examples/Fuller, and the links on this page are relative to that
folder. Keep both files there, outside the pinned studies
tree. Choose a new sibling directory for the study build. The parent
directory must exist and be writable.

```sh
lake exe cache get
lake build LabAudit GrossmanKatz Synergetics CrossMath Connections FullerResearch ObserverResearch WallResearch
lake env python -I -S -B studies/check.py --output ../seven-study-build
```

Wait for `All companion modules passed.` The [study checker](../../../studies/check.py#L126-L140)
normally discards its temporary output. With this option it retains
the modules, including HalfSeven.olean at the top level. Reuse that
same verified output for the same checkout by running only the next
command. If you chose a different directory, replace the first path
after the closing quote.

```sh
lake env python -I -S -B -c "import os,sys,subprocess,pathlib; os.environ['LEAN_PATH']=os.path.abspath(sys.argv[1])+os.pathsep+os.environ['LEAN_PATH']; name='Fuller.Placement.Seven.sharpLinked'; source=pathlib.Path(sys.argv[2]).read_bytes()+('\n#print axioms '+name+'\n').encode(); result=subprocess.run(['lean','-j1','-DwarningAsError=true','--stdin'],input=source,stdout=subprocess.PIPE); sys.stdout.buffer.write(result.stdout); want=repr(name)+' depends on axioms: [propext, Classical.choice, Quot.sound]'; sys.exit(0 if result.returncode==0 and result.stdout.strip()==want.encode() else 1)" ../seven-study-build docs/examples/Fuller/SevenContacts.lean
```

This prepends the retained modules to Lake's normal search path for
one process. The command checks the file and prints Lean's output
without changing the file. Require exit code zero. The command exits
zero only if Lean does and Lean's stdout, after trimming surrounding
whitespace, is exactly the axiom report for `sharpLinked` listing
`propext`, `Classical.choice` and `Quot.sound`. An extra axiom or a
missing report makes it exit one. Lean's stderr is not checked.
The separate example is outside the study checker's source count.
