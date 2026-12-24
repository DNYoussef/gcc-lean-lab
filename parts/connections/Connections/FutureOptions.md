# Can an objection change tomorrow's ballot?

A council votes to renew a contract. The clerk publishes the verdict and the
guest's reply. Tomorrow the council reaches the same agenda stage in every case.
Renewal stays available. The question is whether objecting today makes an
appeal available tomorrow.

| Rule in force | Next ballot after assent | Next ballot after objection | Did the objection add an option? |
| --- | --- | --- | --- |
| Renewal only | Renew | Renew | No |
| Appeal on objection | Renew | Renew or appeal | Yes |
| Standing right of appeal | Renew or appeal | Renew or appeal | No |

The minutes rule ignores the menu, so all three publish the same verdict and
reply for each reply. The theorem sameMinutes checks the first two rows.
After an objection, the second and third ballots agree even though only the
second gained an option. [missBefore](FutureOptions.lean#L48-L57)
[Minutes and appeal test](FutureOptions.lean#L100-L120)
After assent, the first two ballots agree. The availability of an appeal
after objection distinguishes them. [Assent-only witness](FutureOptions.lean#L37-L46)

## What evidence settles it?

Fix a list of checks in advance. Each check asks whether one named action
is available after one specified reply. The theorem assumes named actions
can be told apart (decidable equality). Allow every possible arrangement
of those permissions, and hold everything else fixed. A plan determines
whether the objection added any option exactly when it checks every optional
action under **both** replies. For an omitted check, change just that permission
as in the table. Every reported answer stays the same while the answer about
a new option reverses. On an infinite action type the theorem describes what
observations determine; it makes no finite search promise.
[Exact condition and witnesses](FutureOptions.lean#L10-L87)

Two alternatives have different evidence requirements.

- If an independent rule already rules out every optional action after assent,
  finding any enabled optional action after an objection establishes a gain.
  [Known baseline](FutureOptions.lean#L89-L98)
- If a finite list covers every optional action, and every old
  permission persists, a larger count of enabled optional actions is equivalent to gaining an
  option. Compare counts on the same list. Without that retention promise,
  one optional action can replace another. Both optional-action counts are one even though
  the second action is new. Renewal adds one to both full ballots. [Counting test and counterexample](FutureOptions.lean#L164-L183)

An option becoming available establishes permission in this model. Exercising
that option, getting a hearing and changing a verdict would require further
observations. The two replies represent a controlled comparison of policy
branches. One historical ballot may reveal just one branch.

## Passage and related proofs

James P. Carse, *Finite and Infinite Games* (The Free Press, 1986,
ISBN 0-02-905980-1), section 78, opening, printed p. 111. The reading
paraphrases the passage as a story shaping what choices are about. It asks,
as an interpretation, whether participants can reshape the menu of choices.
The next ballot tests one narrow version of that question.
[Carse reading and edition note](/docs/reading/Carse.md#passage-checks)

The existing Voice model asks whether observers, each using only their
own record, can follow one common rule whose allowed actions give different
public outputs for every specified pair of worlds. The Council example distinguishes
a verdict from publishing the reply. Here the verdict, minutes rule and next
agenda stage are fixed, and it is the membership of the next menu that varies.
The Meaning examples already show how a proposal can advance an otherwise
idle agenda. [colourIff](/studies/passages/Voice.lean#L38-L54) |
[council](Council.lean#L59-L63) |
[Agenda sensitivity and wired control](/studies/agency/Meaning.lean#L125-L152)

## Check the proof

With the repository's Lean 4.28.0 toolchain, run from its root:

```text
lake env lean -j1 -DwarningAsError=true parts/connections/Connections/FutureOptions.lean
```

For the standalone two-file packet, select Lean 4.28.0 and run in the
directory holding this page. The Voice, Council, Meaning and Carse links
resolve in the repository when this page is in parts/connections/Connections.
Check that the first command reports version 4.28.0.

```text
lean --version
lean -j1 -DwarningAsError=true FutureOptions.lean
```

The module imports Std. Append the following to a temporary copy and run
the standalone command on that copy. This positive control must compile.

~~~lean
open Connections.FutureOptions
example : Not (Identifies (fun (reply : Bool) (_ : Unit) => reply)) := appealTest.1
~~~

Then append this attempted proof to the same copy and rerun. Count the
control only if Lean reports exactly one error, at rfl in the false branch,
where the goal is false = true. The positive control above proves the
post-objection-only observation is insufficient.

~~~lean
example : Identifies (fun (reply : Bool) (_ : Unit) => reply) := by
  apply (identifiesIff _).mpr
  intro reply action
  cases reply <;> rfl
~~~
