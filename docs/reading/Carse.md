# Carse | What changes when someone answers?

A guest can change the public minutes while every vote stays fixed. Would that count as participation? First choose what must change. Then ask whether each observer can act on the evidence available to them.

## Passage checks

James P. Carse, *Finite and Infinite Games* (The Free Press, 1986, ISBN 0-02-905980-1). The [publisher record](https://www.simonandschuster.com/books/Finite-and-Infinite-Games/James-Carse/9781476731711) identifies the book under a different ISBN and provides bibliographic context only. The table uses printed pages in the edition cited here. Use the numbered sections if your pagination differs. The questions and tests below are interpretations.

| Section | Pages | Passage and question |
| --- | --- | --- |
| 43 | 54-55 | Carse contrasts taking an opposing position with inviting an audience to participate in the activity. Does reversing a decision change who takes part? |
| 75 | 107-108 | Explanation can impose silence, including when someone speaks for others. What can an objection change? |
| 76 | 108-110 | Addressing someone raises the question of how people continue together. Can an output depend on two inputs without such an exchange? |
| 77 | 110-111 | The listener's response matters to speech itself. Is the decision still open when the answer comes? |
| 78 | 111, opening | A story can shape what choices are about. Can participants reshape the menu of choices? |
| 98 | 145-146 | Carse contrasts a choir's resonance with amplification. Mixing two recordings preserves both signals without either singer hearing the other. The recording test is ours. |

The fixed-decision reading tests whether a reply can affect a specified result. A second reading asks who can alter the activity, audience or future agenda. Neither necessity nor sufficiency for that second reading follows from the test below.

## What the mathematical test says

Every observer must be able to select the same action from their own record alone. One rule must distinguish all the pairs of situations that the modeller specifies. Call each situation a world. The modeller also decides what each person sees, which actions are allowed and what part of each action becomes public. To single out a speaker, explicitly say which pairs differ only in that speaker's reply. This remains a comparison between stipulated worlds.

Assume the action type is nonempty. Link worlds if any observer sees the same record in both. Close these links into components by allowing chains in either direction. [The rule exists exactly when](../../studies/passages/Voice.lean#L38-L54) each component can be assigned a public output from one action allowed throughout that component, with different outputs for every requested pair. A request inside one component fails. Equal outputs from different actions in separate worlds need not yield a common action. [Three fully visible worlds](../../studies/passages/Voice.lean#L103-L124) with two available outputs allow any single distinction, yet cannot all receive different outputs at once.

## Four worlds to check

The council member votes yes or no. The guest answers yes or no. Compare both guest replies at each fixed vote. Each of two clerks must produce the same action, a verdict and a copy of the reply. The verdict always follows the vote or always reverses it.

| Information | Public result | Can one rule distinguish both pairs? |
| --- | --- | --- |
| Both see both inputs | Verdict | No. Reversing all verdicts still ignores the reply. |
| Both see both inputs | Whole log | Yes, under either verdict convention. |
| One clerk sees only the vote | Whole log | No. The hidden reply leaves that clerk's observation unchanged. |

Hold the vote at yes and switch the guest's answer from no to yes. If the verdict follows the vote, it remains yes. The published log changes from (yes, no) to (yes, yes). A clerk who sees only the vote cannot tell which log to produce.

[Connections.Council.council](../../parts/connections/Connections/Council.lean#L59-L63) checks the four worlds under both verdict conventions. It applies the test to two public outputs, the verdict and the whole log. The [standalone file](../../parts/connections/Connections/Council.lean#L1-L24) imports only Std. It defines the two observation schemes and restates the conditions of [Carse.Voice.Responsive](../../studies/passages/Voice.lean#L46-L48) for this model. The [optional check in Council.md](../../parts/connections/Connections/Council.md) at lines 86 to 102 imports both modules and tests whether the two propositions agree by definition.

For the general argument, compare [common actions](../../studies/cooperation/Carse/Cooperation.lean#L11-L34) with [two possible replies](../../studies/cooperation/Carse/Reading.lean#L258-L276). The [projection example](../../studies/passages/Voice.lean#L14-L31) shows how hiding the reply erases a distinction.

**What remains open?** Compare tomorrow's attainable choices after two different logs with today's verdict held fixed. A later change of audience or agenda would matter to the broader reading even if today's verdict never moves.
