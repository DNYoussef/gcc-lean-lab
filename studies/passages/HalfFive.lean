import HalfWheel
import HalfClique

/- If eight of the ten pairs are linked, the two missing pairs must be
   disjoint or have one member in common. Work from the eight links in
   each case. A shared corner is a witness, not a prescribed label. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement.Five
open Synergetics Unlabeled

structure Names (A B C D E : Idx) : Prop where
  ab : Ne A B
  ac : Ne A C
  ad : Ne A D
  ae : Ne A E
  bc : Ne B C
  bd : Ne B D
  be : Ne B E
  cd : Ne C D
  ce : Ne C E
  de : Ne D E

variable {f : Family} {r : Real} {A B C D E : Idx}
  (reg : forall m, Regular (f m) r) (h : NoThree f)

include reg h

theorem rim (d : Names A B C D E)
    (la : Linked f E A)
    (lb : Linked f E B)
    (lc : Linked f E C)
    (lg : Linked f E D)
    (lx : Linked f A B)
    (ly : Linked f B C)
    (lz : Linked f C D)
    (lw : Linked f D A) : False := by
  refine Exists.elim la ?_
  intro a pa
  refine Exists.elim lb ?_
  intro b pb
  refine Exists.elim lc ?_
  intro c pc
  refine Exists.elim lg ?_
  intro g pg
  refine Exists.elim lx ?_
  intro x px
  refine Exists.elim ly ?_
  intro y py
  refine Exists.elim lz ?_
  intro z pz
  refine Exists.elim lw ?_
  intro w pw
  have o : Rim.Hub r a b c g :=
    Rim.Hub.mk (reg E).1
      (spacing reg h pa pb d.ae.symm d.be.symm d.ab)
      (spacing reg h pb pc d.be.symm d.ce.symm d.bc)
      (spacing reg h pc pg d.ce.symm d.de.symm d.cd)
      (spacing reg h pg pa d.de.symm d.ae.symm d.ad.symm)
      (spacing reg h pa pc d.ae.symm d.ce.symm d.ac)
      (spacing reg h pb pg d.be.symm d.de.symm d.bd)
  apply Rim.noCycle (t := Rim.parameter r x c g) (z := Rim.parameter r y g a)
    (w := Rim.parameter r z a b) (v := Rim.parameter r w b c)
  . exact Rim.follow o
      (spacing reg h px pa.rev d.ab d.ae d.be)
      (spacing reg h px.rev pb.rev d.ab.symm d.be d.ae)
      (spacing reg h py pb.rev d.bc d.be d.ce)
      (spacing reg h py.rev pc.rev d.bc.symm d.ce d.be)
      (spacing reg h px.rev py d.ab.symm d.bc d.ac)
      (distinct h px pc.1 d.ab d.ae d.be)
      (distinct h px pg.1 d.ab d.ae d.be)
      (distinct h py pa.1 d.bc d.be d.ce)
  . exact Rim.follow o.turn
      (spacing reg h py pb.rev d.bc d.be d.ce)
      (spacing reg h py.rev pc.rev d.bc.symm d.ce d.be)
      (spacing reg h pz pc.rev d.cd d.ce d.de)
      (spacing reg h pz.rev pg.rev d.cd.symm d.de d.ce)
      (spacing reg h py.rev pz d.bc.symm d.cd d.bd)
      (distinct h py pg.1 d.bc d.be d.ce)
      (distinct h py pa.1 d.bc d.be d.ce)
      (distinct h pz pb.1 d.cd d.ce d.de)
  . exact Rim.follow o.turn.turn
      (spacing reg h pz pc.rev d.cd d.ce d.de)
      (spacing reg h pz.rev pg.rev d.cd.symm d.de d.ce)
      (spacing reg h pw pg.rev d.ad.symm d.de d.ae)
      (spacing reg h pw.rev pa.rev d.ad d.ae d.de)
      (spacing reg h pz.rev pw d.cd.symm d.ad.symm d.ac.symm)
      (distinct h pz pa.1 d.cd d.ce d.de)
      (distinct h pz pb.1 d.cd d.ce d.de)
      (distinct h pw pc.1 d.ad.symm d.de d.ae)
  . exact Rim.follow o.turn.turn.turn
      (spacing reg h pw pg.rev d.ad.symm d.de d.ae)
      (spacing reg h pw.rev pa.rev d.ad d.ae d.de)
      (spacing reg h px pa.rev d.ab d.ae d.be)
      (spacing reg h px.rev pb.rev d.ab.symm d.be d.ae)
      (spacing reg h pw.rev px d.ad d.ab d.bd.symm)
      (distinct h pw pb.1 d.ad.symm d.de d.ae)
      (distinct h pw pc.1 d.ad.symm d.de d.ae)
      (distinct h px pg.1 d.ab d.ae d.be)

theorem four (d : Names A B C D E)
    (la : Linked f A B)
    (lb : Linked f A C)
    (lc : Linked f A D)
    (lx : Linked f C D)
    (ly : Linked f B D)
    (lz : Linked f B C)
    (lp : Linked f A E)
    (lq : Linked f B E) : False := by
  refine Exists.elim la ?_
  intro a pa
  refine Exists.elim lb ?_
  intro b pb
  refine Exists.elim lc ?_
  intro c pc
  refine Exists.elim lx ?_
  intro x px
  refine Exists.elim ly ?_
  intro y py
  refine Exists.elim lz ?_
  intro z pz
  refine Exists.elim lp ?_
  intro p pp
  refine Exists.elim lq ?_
  intro q pq
  have o : Oct r a b c x y z :=
    Oct.mk
      (distinct h px pa.1 d.cd d.ac.symm d.ad.symm)
      (distinct h py pb.1 d.bd d.ab.symm d.ad.symm)
      (distinct h pz pc.1 d.bc d.ab.symm d.ac.symm)
      (Four.mk
        (spacing reg h pa pb d.ab d.ac d.bc)
        (spacing reg h pa.rev py d.ab.symm d.bd d.ad)
        (spacing reg h px pb.rev d.cd d.ac.symm d.ad.symm)
        (spacing reg h px.rev py.rev d.cd.symm d.bd.symm d.bc.symm))
      (Four.mk
        (spacing reg h pb pc d.ac d.ad d.cd)
        (spacing reg h pb.rev pz.rev d.ac.symm d.bc.symm d.ab)
        (spacing reg h py.rev pc.rev d.bd.symm d.ad.symm d.ab.symm)
        (spacing reg h py pz d.bd d.bc d.cd.symm))
      (Four.mk
        (spacing reg h pc pa d.ad d.ab d.bd.symm)
        (spacing reg h pc.rev px.rev d.ad.symm d.cd.symm d.ac)
        (spacing reg h pz pa.rev d.bc d.ab.symm d.ac.symm)
        (spacing reg h pz.rev px d.bc.symm d.cd d.bd))
  exact Clique.atCorner o (reg A).1
    (spacing reg h pp pa d.ae d.ab d.be.symm)
    (spacing reg h pp pb d.ae d.ac d.ce.symm)
    (spacing reg h pp pc d.ae d.ad d.de.symm)
    (spacing reg h pq pa.rev d.be d.ab.symm d.ae.symm)
    (spacing reg h pq py d.be d.bd d.de.symm)
    (spacing reg h pq pz d.be d.bc d.ce.symm)
    (spacing reg h pp.rev pq.rev d.ae.symm d.be.symm d.ab)

end Fuller.Placement.Five
