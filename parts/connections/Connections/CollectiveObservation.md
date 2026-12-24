# Who can supply the bit?

Two specialists must publish the same forecast of a sum. Each knows one
of its two terms. A bit from the first specialist halves the worst error
in this example. A bit from someone who sees both terms eliminates it.
The two messages have the same length and require different access.

## A pair of actual counts

In a finite crystal model, two alternatives have identical records through
walk length 28, even including the two separate deletion histories and
specified metric readings. At length 29 the joint counts differ by
71,850,564,528,600. See [Fuller.Synergy.indistinguishable](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/fuller/Synergy.lean#L45-L55)
and [Twist.seven](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/parts/synergetics/Synergetics/TwistExact.lean#L80-L84).
The best single forecast from that common record has worst absolute error
35,925,282,264,300 for these two alternatives
([Fuller.Synergy.sharp_error](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/fuller/Synergy.lean#L78-L88)).

Now take two copies. Each copy can have the lower or higher count, in
all four combinations. The target is the sum of the two length-29 counts.
Give each specialist an additional accurate bit identifying the alternative
in their own copy. This bit is an assumption. It cannot be read from the
common record. Both count values are known. Both specialists must give
the same integer answer in every case, without seeing the other's answer.

| Extra public message | Smallest guaranteed absolute error |
| --- | ---: |
| None | 71,850,564,528,600 |
| First specialist's bit | 35,925,282,264,300 |
| Whether the two bits differ | 0 |

These are calculated bounds for a constructed two-copy decision problem.
There are no frequency or independence assumptions.

## Why the three answers differ

The [silent](CollectiveObservation.lean#L20) theorem forces one answer for
all four cases. From low-low to high-low the second specialist's report
does not change. From high-low to high-high the first report does not
change. Agreement carries the answer between these extremes. The sum
of one low and one high count is their midpoint.

The [oneWay](CollectiveObservation.lean#L51) strategy lets both add the
first count to the rounded-down midpoint of the second count's range.
Even a larger alphabet ([senderBound](CollectiveObservation.lean#L39)) cannot inform
the sender about the other term. Holding the first count fixed still
leaves two totals a full count gap apart.

The [parity](CollectiveObservation.lean#L63) message lets each specialist use their
own bit to recover the other. The public message alone does not determine
the sum. When the bits agree, both low-low and high-high remain possible.
Supplying that message requires additional access. Sending a bit from
the first specialist alone cannot reproduce parity for all four cases.
The second specialist's case follows by symmetry and is not separately
checked in the proof.

## What is linked

[commonPolicy](CollectiveObservation.lean#L83) proves the equivalence
between two agreeing local rules and a common policy with one decoder
per observer. The latter expands [Carse.Cooperation.Implementable](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/cooperation/Carse/Cooperation.lean#L17-L18)
on the four worlds with the indicated reports. The silent proof uses the
same alternating links as [agreementIff](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/cooperation/Carse/Cooperation.lean#L32-L34).
Here the agreed action is an approximate sum. Parity is the information
used to recover it, rather than the requested answer.

## Two checked uses

The standalone theorem [seven](CollectiveObservation.lean#L70) takes the count
gap as a premise. This first example gets that premise from the crystal model.

```lean
import Synergetics.TwistExact
import Connections.CollectiveObservation

open Connections.CollectiveObservation

example (r : Nat) :
    let a := Synergetics.Vacancy.deletedPair 7 (14,2,1) (-12,-1,2) 29
    let b := Synergetics.Vacancy.deletedPair 7 (14,2,1) (-12,1,-2) 29
    (Agree a b r (fun _ _ => ()) <-> 71850564528600 <= r) /\
    (Agree a b r (fun x _ => x) <-> 35925282264300 <= r) /\
    Agree a b 0 xor :=
  seven _ _ _ Synergetics.Vacancy.Twist.seven.2.1
```

The second example imports the companion study's actual definition of
implementability. Lean unfolds it when applying `commonPolicy`. Thus the
decoders act on the same reports, with the same error allowance, in both
formulations.

```lean
import Carse.Cooperation
import Connections.CollectiveObservation

open Connections.CollectiveObservation

example {M : Type} (a b r : Nat) (msg : Bool -> Bool -> M) :
    Agree a b r msg <->
      exists policy : Prod Bool Bool -> Nat,
        Carse.Cooperation.Implementable (report msg) policy /\
        forall w, fits (policy w) (count a b w.1 + count a b w.2) r :=
  commonPolicy a b r msg
```

## Replay from the repository root

For the standalone file use the `lean` executable from the official
Lean 4.28.0 distribution's `bin` directory, with `LEAN_PATH` unset.
Only the distribution's own Std library is needed.

```text
lean -j1 -DwarningAsError=true parts/connections/Connections/CollectiveObservation.lean
```

For the examples use the repository's pinned dependencies. Save the two
Lean blocks separately outside the checkout, for example as
`CountsExample.lean` and `PolicyExample.lean`. Build the two lab modules
and check the first block using the path to your saved file:

```text
lake build Synergetics.TwistExact Connections.CollectiveObservation
lake env lean -j1 -DwarningAsError=true /path/to/CountsExample.lean
```

The companion study lives under `studies/cooperation`, outside the default
Lake library. If necessary build the companion modules once into a new
directory outside the checkout, using the repository's study checker:

```text
lake build LabAudit GrossmanKatz Synergetics CrossMath Connections FullerResearch ObserverResearch WallResearch
lake env python -I -S -B studies/check.py --output /path/to/new-study-output
```

With the compiled companion output, run this command as one line. Replace
both example paths. It adds the study library to the lab's existing
module search path only for the child compiler:

```text
lake env python -c "import os,subprocess,sys; env=dict(os.environ); env['LEAN_PATH']=os.pathsep.join([sys.argv[1],env['LEAN_PATH']]); sys.exit(subprocess.call(['lean','-j1','-DwarningAsError=true',sys.argv[2]],env=env))" /path/to/new-study-output /path/to/PolicyExample.lean
```
