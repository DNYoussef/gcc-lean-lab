import Discovery.Decoder

namespace Discovery.Ring

variable {I : Type*} [DecidableEq I]

private theorem count_le_card (s bad : Finset I) (f : I -> Option Real)
    (test : Option Real -> Bool)
    (bound : forall j, Membership.mem s j -> test (f j) = true -> Membership.mem bad j) :
    (s.toList.map f).countP test <= bad.card := by
  rw [List.countP_map, List.countP_eq_length_filter,
    <- List.toFinset_card_of_nodup (s.nodup_toList.filter _)]
  apply Finset.card_le_card
  intro j hj
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Function.comp_apply] at hj
  exact bound j hj.1 hj.2

/-- Whenever the schedule separates all states, the midpoint decoder recovers
the true state. Erasures and arbitrary replacements are budgeted globally.
The replacement set may include erased trials. -/
theorem decode_schedule {s E B : Finset I} {w : I -> Bool} {e t : Nat}
    {u g p noise : Real} (i : State) (y : I -> Real)
    (hg : 0 < g) (hp : g <= p) (hn : 0 <= noise)
    (works : SnapshotWorks s w u g noise e t)
    (he : E.card <= e) (hb : B.card <= t)
    (clean : forall j, Membership.mem s j -> Not (Membership.mem E j) -> Not (Membership.mem B j) ->
      abs (y j - p * snapshot u i (w j)) <= noise) :
    let xs := fun v => (s.filter fun j => w j = v).toList.map
      (fun j => if Membership.mem E j then none else some (y j))
    lookupState (majorityBit ((xs false).map (readBit (g * amplitude u / 2))))
      (majorityBit ((xs true).map (readBit (g * amplitude u / 2)))) = some i := by
  obtain sound := (snapshot_iff hg hn).mp works
  intro xs
  apply decode_snapshots u g p noise i xs hg hp hn sound.1
  intro v
  have missing : (xs v).countP Option.isNone <= E.card := by
    apply count_le_card
    intro j _ h
    by_contra hE
    simp [hE] at h
  have wrong : (xs v).countP (outlier (p * snapshot u i v) noise) <= B.card := by
    apply count_le_card
    intro j hj h
    obtain hmem := Finset.mem_filter.mp hj
    by_contra hB
    by_cases hE : Membership.mem E j
    . simp [hE, outlier] at h
    . have hgood := clean j hmem.1 hE hB
      rw [hmem.2] at hgood
      simp [hE, outlier, not_lt.mpr hgood] at h
  have size : e + 2 * t < (xs v).length := by simpa [xs] using sound.2 v
  omega

end Discovery.Ring
