# Can two people act on a fact neither one can name?

Two operators each choose a side, left or right, before seeing the
other person's choice. The job can require the same side or opposite
sides. Each person has a local orientation and a mode, low or high.
The first may send one message to the second before both act.

In the example below, **two possible messages suffice to coordinate.
Four are necessary to tell the second person which relation is required.**
Coordination is impossible without a message.
These are worst-case alphabet sizes, not average
lengths or estimates of the value of a measurement.

## Try all four rows

The job calls for opposite sides if the orientations differ. Reverse
that instruction when both modes are high. Each report below lists
orientation first. S means same, D means different.

| First report / second report | Left low | Right low | Left high | Right high |
| --- | --- | --- | --- | --- |
| Left low | S | D | S | D |
| Right low | D | S | D | S |
| Left high | S | D | D | S |
| Right high | D | S | S | D |

Every row and column contains both instructions. Neither person's
report alone determines the joint instruction. Now tell the second
person the first person's mode. Read the first two rows for low mode
and the last two for high mode. In each pair the entries are opposites
in every column. The mode alone still leaves both instructions possible.
This last observation follows by inspection of the table.

Here is a working rule. The first person sends only the mode and
chooses their own orientation. The second chooses their own orientation
unless both modes are high, in which case they switch. For example,
with Right high and Left high the first chooses right. The second
switches to right. The required answer is S.

To see why coordination needs a message, look at just the Left low and Left high
rows and columns. The first row requires S twice. The second requires
S then D. With no message the second operator cannot both keep and
change their action between those columns. Yet at every cell each
possible first action has an allowed partner, and conversely. Checking
the two sets of individual permissions would miss the failure.

## A pencil test for any binary table

Pick a reference column. In each row put a mark wherever the entry
differs from that row's reference entry. Using the first column as
reference, the table above gives two patterns, with marks in columns
2 and 4 or in columns 2 and 3. Choosing a different column can move
the marks while preserving the number of patterns.

- To coordinate, send the pattern. The first action encodes the
  reference entry, using left for S and right for D. The second action
  is right on a mark and left otherwise. This realizes the whole row.
- Conversely, two rows with the same message give the second operator
  the same action in each column. Changing the first action can only
  complement the whole row. The two patterns must therefore be equal.
- To announce the relation, the second operator needs the whole row.
  Any two rows differing even once must send different messages.
  Sending the row itself always works.

Thus the smallest alphabet for coordination has one symbol per distinct
pattern. For direct reporting it has one per distinct row. With a finite
nonempty table, each pattern accounts for at most two rows, a row and
its complement. The example attains that factor of two. These counts
follow by hand from the implications in the proof.

## What the lab already separates

In the lab's Fuller study,
[Fuller.Synergy.indistinguishable](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/fuller/Synergy.lean#L45-L55)
gives equal observations for two site choices even with the two
individual records and 29 joint readings. Here the full pair of reports
determines the requirement, but each party sees only one report.

[Carse.Cooperation.agreementIff](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/cooperation/Carse/Cooperation.lean#L30-L34)
asks when everyone can give the same allowed answer from separate
reports. In [Carse.Cooperation.noPrivateParity](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/cooperation/Carse/Cooperation.lean#L58-L66)
the two parties cannot both recover the parity of two bits, each from
their own bit alone.
Our operators need only achieve a relation between their actions.
This is why complementary rows can share a message. These examples
compare formal models. The table is our construction.

## What is checked

[SharedEvidence.lean](SharedEvidence.lean) uses only Std. In namespace
Connections.SharedEvidence, announceIff characterizes direct reporting
for a fixed message map. Theorem coordinateIff reduces coordination to
reporting the pattern for any chosen reference column. Theorem rectangle
gives the two-row obstruction. Theorem hidden compares the two low-mode
reports while fixing the other person's report. The high-mode comparison
above is a table check. Theorems modes and fullRows characterize the
two message requirements. Theorem split tests specific message rules.

The proofs assume deterministic rules, all report pairs possible,
unaltered one-way delivery, no further observations and a requirement
of success in every case. They leave noisy delivery, missing pairs
and expected loss open.

With Lean 4.28.0 run this command from the source directory.

    lean -j1 -DwarningAsError=true SharedEvidence.lean
