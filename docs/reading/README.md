# Reading the research

A guest can change the minutes without changing the vote. A joint can
seem free to move until you check its acceleration. Start with a question,
then try changing one assumption in the example.

The [guide to all 22 studies](StudyGuide.md) pairs a plain-language
question with each draft and its earlier review. The examples below test specific
claims. Each article explains where its conclusions stop.

## Voice, choice and structure

* [Carse on participation](Carse.md) asks what changes when a guest
  answers. For each possible vote, compare the two guest replies.
* [Agency and exit](AgencyAndExit.md) follows a command from the switch
  to its effect. When can a second way out fail with the first?
* [Fuller on counting turns](Fuller.md) asks whether one turn measures
  a change or a total. Among five equal regular tetrahedra with no
  corner shared by three, how many pairs can share a corner? Try
  [seven contacts in Lean](../examples/Fuller/SevenContacts.md).

The [guide to the 266 Lean study files](Reference.md) groups the
[agency](AgencyReference.md), [cooperation](CooperationReference.md),
[book passages](PassageReference.md), [connections](ConnectionReference.md),
[power charts](PowerReference.md) and [bounds](BoundsReference.md)
by the questions they answer. A link can point to a definition, a
worked example or an import file as well as a theorem.

## Geometry and measurement

| Question | Reading | Try it |
| --- | --- | --- |
| Can every small block pass while the whole matrix fails? | [Local positivity](PositiveKernels.md) | [Check the repair](../examples/PositiveKernels/check.py) |
| Which way can a joint move after one bar comes out? | [What one bar can stop](LocalRigidity.md) | [Test all 30 deletions](../examples/Rigidity/check.py) |
| Can distance alone tell two vacancy patterns apart? | [Crystal sites and edge flips](CrystalGeometry.md) | [Compare the patterns](../examples/CrystalGeometry/check.py) |
| What does a second kind of neighbor sum reveal? | [Five modes on the E8 roots](ContactModes.md) | [Select each mode](../examples/ContactModes/check.py) |
| How many views recover a quartic in eight variables? | [Rotating the E8 frame](TensorReadings.md) | [Test four views](../examples/Orientations/check.py) |

## Observations and decisions

| Question | Reading | Try it |
| --- | --- | --- |
| Can a test survive a change of scale or sample times? | [Coordinates and mixtures](ChartsAndMixtures.md) | [Change the grid](ChartsAndMixtures.md#replay-the-examples) |
| Can one correction fit several observations? | [Shared choices](Consistency.md) | [Test a common fit](../examples/Consistency/check.py) |
| Can agreement on every overlap hide a contradiction? | [Information lost in groups](InformationLoss.md) | [Count compatible triples](InformationLoss.md#replay-with-python-3) |
| How much history does a prediction need? | [Memory and forecast error](Prediction.md) | [Compare two histories](Prediction.md#try-the-counterchecks) |

## Networks and change

| Question | Reading | Try it |
| --- | --- | --- |
| Can we restart heat flow from the visible temperatures alone? | [What survives averaging](Averaging.md) | Change the mass at one end of the three-site path. |
| Can two links pass separately and fail together? | [Network stability](NetworkStability.md) | [Check the six-site ring](NetworkStability.md#replay-with-python-3) |
| Why would two instruments favor different angles? | [Ring calibration and hidden states](Rings.md) | Compare the three rates after a 60-degree kick. |

For Python examples, use Python 3.10 or later with assertions enabled.
Some links open a short code block in the article. For a linked script,
run it from the repository root with the path beginning at
`docs/examples/`. For example, run
`python -I -S -B docs/examples/Rigidity/check.py`. Keep the
[chosen rows](../examples/Orientations/minor.json) beside the four-view script.

The [review record](review-record.md) says how these pages were reviewed
and what is still open.
