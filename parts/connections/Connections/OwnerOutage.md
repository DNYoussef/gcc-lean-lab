# Can both travelers leave if one owner withdraws?

Two travelers can each use any of three seats. One owner controls seats
1 and 2. Another controls seat 3. Either traveler can leave alone after
either owner withdraws. If the first owner withdraws, only seat 3 remains.
A right that works for each person separately fails when both exercise it.

| Three original seats | Worst loss | Seats left | Can both leave? |
| --- | ---: | ---: | --- |
| Different owner for each seat | 1 | 2 | Yes |
| One owner controls two seats | 2 | 1 | No |
| Same two owners plus one protected spare | 2 | 2 | Yes |

The theorems [independent](OwnerOutage.lean#L103), [alone](OwnerOutage.lean#L108)
and [repair](OwnerOutage.lean#L113) check these cases. With the spare,
if seats 1 and 2 disappear, use seat 3 and the spare. If seat 3 disappears,
use 1 and 2. Alternatively, place seat 2 with a third independent owner.
That restores the first row without adding a seat.

## How many protected seats are necessary?

Start with fixed lists of seats each traveler can actually use. Count
each seat once, even if it occurs on several lists. A dispatcher sees
which owner withdrew and can reassign everyone before the deadline.

1. For each nonempty group, combine its lists. Count the distinct seats
   the group would lose to the largest single owner in that combined list.
2. Subtract that loss from the combined seat count. If fewer seats remain
   than travelers in the group, record the shortfall. Otherwise record zero.
3. Take the largest shortfall across groups. This many protected seats
   usable by everyone are necessary and sufficient. An empty passenger
   list requires none.

Why check smaller groups? With one owner gone, a train could have
enough seats overall while two people both require the last accessible
seat. A spare can cover only one traveler. Every group must have at
least as many surviving options as members. For each outage, Hall's
marriage theorem says these inequalities also suffice for an assignment
to distinct seats. Because reassignment follows observation, a different
assignment may be used for each owner.

[concentration](OwnerOutage.lean#L46) checks every group and owner.
[exactSpares](OwnerOutage.lean#L67) proves the maximum shortfall formula
for finite sets. [common](OwnerOutage.lean#L78) proves that checking
the whole population suffices when everyone has the same menu.

## What changed?

[Revision.sharedReserve](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/agency/Revision.lean#L20-L28)
allows any losses up to a fixed number of seats. One owner can withdraw
more than one seat. Treating the largest owner's entire fleet size as an
arbitrary seat failure budget can also demand too many backups for a
group served by other owners. Here the loss is counted within each group.
[Sol.Departure.blockedIff](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/agency/Departure.lean#L20-L29)
asks whether a single traveler has any remaining route. Those individual
checks do not settle concurrent capacity.

The owner set is assumed nonempty for the operational interpretation.
A plan for any one withdrawal is usable without a withdrawal as well.
Each original seat has one controlling owner. Spares survive every
modeled withdrawal. A spare controlled by a vulnerable owner belongs
in the ordinary lists instead. This capacity test does not handle changing
outages, multiple dependencies per seat, hidden withdrawals, or the
cost of making routes usable. It counts seats, not incentives.

## How many instructions must the dispatcher be able to send?

Both repairs keep two seats available. They differ in the number of
instructions needed to reach those seats. Suppose exactly one owner
withdraws. The dispatcher sees a report about that withdrawal and can
send one common instruction. Each traveler knows their role in the
ordered pair of seats named by the instruction. Neither traveler sees
local status or gets a retry. Reports and instructions arrive intact.

| Repair | Withdrawal | Seats for travelers A and B, in order |
| --- | --- | --- |
| Three independent owners | Seat 1 lost | 2 and 3 |
| Three independent owners | Seat 2 lost | 1 and 3 |
| Three independent owners | Seat 3 lost | 1 and 2 |
| Two owners and protected seat 4 | Seats 1 and 2 lost | 3 and 4 |
| Two owners and protected seat 4 | Seat 3 lost | 1 and 2 |

With three owners each plan skips just one seat. It can handle only
that seat's loss. With two owners only seat 4 survives both possible
withdrawals, too little for a common plan. In either arrangement the
dispatcher must distinguish the owners. A report that merges even two
possible withdrawals defeats every deterministic scheme here, however
many instructions it offers.

[three](Dispatch.lean#L63) and [two](Dispatch.lean#L67) give the exact
conditions. If the report identifies the withdrawing owner, three
possible instructions suffice and are necessary in the first arrangement,
two in the second. These are alternative messages, not bits or repeated
transmissions. [skip](Dispatch.lean#L55) and [backup](Dispatch.lean#L60)
give the plans above, numbering original seats from zero and using a
separate type for the spare. [separated](Dispatch.lean#L20) explains
why the lower bound works. Other menus may admit a plan that handles
several withdrawals and need less information.

[Dispatch.oneLossIff](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/agency/Dispatch.lean#L311-L320)
covers the first count when a dispatcher knows which seat failed. It also
allows no failure, when any of the listed plans works. The travelers get
only the common instruction. With two messages each of the three seats
can appear in at most one plan. That gives at most three placements for
four required. With three messages the two travelers need six placements
and the bound permits six. Each individual also passes the group test.
The second arrangement can lose two seats together. Its count depends
on which losses can occur together.

## Sources and replay

The proof uses Mathlib's [finite Hall theorem](https://github.com/leanprover-community/mathlib4/blob/8f9d9cff6bd728b17a24e163c9402775d9e6a365/Mathlib/Combinatorics/Hall/Finite.lean#L242-L245).
From the repository root with Lean 4.28.0 and locked dependencies, run

    lake build Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Sum Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Fintype.Powerset Mathlib.Data.Fintype.Fin Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Sum Mathlib.Data.Fintype.Prod
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/OwnerOutage.lean
    lake build Connections.OwnerOutage
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/Dispatch.lean
