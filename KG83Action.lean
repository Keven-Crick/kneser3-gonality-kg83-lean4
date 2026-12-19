import KG83Orbit
import KG83Counts

namespace Kneser3.KG83.Katona

private def sortedTriple (a b c : Fin 8)
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (hbc : b.val ≠ c.val) :
    TripleV 8 :=
  if ab : a.val < b.val then
    if bc : b.val < c.val then
      ⟨(a, b, c), ⟨ab, bc⟩⟩
    else if ac : a.val < c.val then
      ⟨(a, c, b), ⟨ac, by show c.val < b.val; omega⟩⟩
    else
      ⟨(c, a, b), ⟨by show c.val < a.val; omega, ab⟩⟩
  else if ac : a.val < c.val then
    ⟨(b, a, c), ⟨by show b.val < a.val; omega, ac⟩⟩
  else if bc : b.val < c.val then
    ⟨(b, c, a), ⟨bc, by show c.val < a.val; omega⟩⟩
  else
    ⟨(c, b, a), ⟨by show c.val < b.val; omega, by show b.val < a.val; omega⟩⟩

private theorem has1_sortedTriple (a b c i : Fin 8)
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (hbc : b.val ≠ c.val) :
    has1 (sortedTriple a b c hab hac hbc) i ↔ i = a ∨ i = b ∨ i = c := by
  by_cases ab : a.val < b.val <;> by_cases ac : a.val < c.val <;>
    by_cases bc : b.val < c.val <;>
    simp [sortedTriple, ab, ac, bc, has1, or_comm, or_left_comm, or_assoc]

private theorem forward_eq_iff (p : Orbit.Relabeling) (i j : Fin 8) :
    p.forward i = p.forward j ↔ i = j :=
  ⟨fun h => by simpa only [p.backward_forward] using congrArg p.backward h,
    congrArg p.forward⟩

/-- Apply the relabeling to the three labels and sort the images. -/
def relabelTriple (p : Orbit.Relabeling) (t : TripleV 8) : TripleV 8 :=
  sortedTriple (p.forward t.val.1) (p.forward t.val.2.1) (p.forward t.val.2.2)
    (fun h => (triple_ne t).1 ((forward_eq_iff p _ _).mp (Fin.ext h)))
    (fun h => (triple_ne t).2.1 ((forward_eq_iff p _ _).mp (Fin.ext h)))
    (fun h => (triple_ne t).2.2 ((forward_eq_iff p _ _).mp (Fin.ext h)))

theorem has1_relabelTriple (p : Orbit.Relabeling) (t : TripleV 8) (i : Fin 8) :
    has1 (relabelTriple p t) (p.forward i) ↔ has1 t i := by
  unfold relabelTriple
  rw [has1_sortedTriple]
  simp only [forward_eq_iff, has1]

theorem has1_relabelTriple_backward (p : Orbit.Relabeling) (t : TripleV 8) (i : Fin 8) :
    has1 (relabelTriple p t) i ↔ has1 t (p.backward i) := by
  simpa only [p.forward_backward] using has1_relabelTriple p t (p.backward i)

private theorem eq_of_has1_iff {s t : TripleV 8}
    (h : ∀ i, has1 s i ↔ has1 t i) : s = t :=
  ((through3_eq s t).mp
    ⟨(h _).mp (Or.inl rfl), (h _).mp (Or.inr (Or.inl rfl)),
      (h _).mp (Or.inr (Or.inr rfl))⟩).symm

private theorem disj3_iff_no_common (s t : TripleV 8) :
    disj3 s t = true ↔ ∀ i, has1 s i → ¬ has1 t i := by
  have hedge : disj3 s t = true ↔
      ¬ has1 t s.val.1 ∧ ¬ has1 t s.val.2.1 ∧ ¬ has1 t s.val.2.2 :=
    edge3_iff s t
  rw [hedge]
  constructor
  · intro h i hi
    rcases hi with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))⟩

theorem disj3_relabelTriple (p : Orbit.Relabeling) (s t : TripleV 8) :
    disj3 (relabelTriple p s) (relabelTriple p t) = disj3 s t := by
  apply Bool.eq_iff_iff.mpr
  rw [disj3_iff_no_common (relabelTriple p s) (relabelTriple p t), disj3_iff_no_common s t]
  constructor
  · intro hd i hs ht
    exact hd (p.forward i) ((has1_relabelTriple p s i).mpr hs)
      ((has1_relabelTriple p t i).mpr ht)
  · intro hd i hs ht
    exact hd (p.backward i) ((has1_relabelTriple_backward p s i).mp hs)
      ((has1_relabelTriple_backward p t i).mp ht)

namespace Orbit.Relabeling

/-- The identity on ground labels. -/
def identity : Relabeling where
  forward := id
  backward := id
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- Reverse a relabeling by exchanging its two maps. -/
def inverse (p : Relabeling) : Relabeling where
  forward := p.backward
  backward := p.forward
  backward_forward := p.forward_backward
  forward_backward := p.backward_forward

/-- Composition in function order: apply q, then p. -/
def compose (p q : Relabeling) : Relabeling where
  forward i := p.forward (q.forward i)
  backward i := q.backward (p.backward i)
  backward_forward i := by simp only [p.backward_forward, q.backward_forward]
  forward_backward i := by simp only [q.forward_backward, p.forward_backward]

end Orbit.Relabeling

theorem relabelTriple_identity (t : TripleV 8) :
    relabelTriple Orbit.Relabeling.identity t = t := by
  apply eq_of_has1_iff
  intro i
  exact has1_relabelTriple_backward _ t i

theorem relabelTriple_compose (p q : Orbit.Relabeling) (t : TripleV 8) :
    relabelTriple (p.compose q) t = relabelTriple p (relabelTriple q t) := by
  apply eq_of_has1_iff
  intro i
  simp only [has1_relabelTriple_backward, Orbit.Relabeling.compose]

theorem relabelTriple_inverse (p : Orbit.Relabeling) (t : TripleV 8) :
    relabelTriple p.inverse (relabelTriple p t) = t := by
  apply eq_of_has1_iff
  intro i
  simp only [has1_relabelTriple_backward, Orbit.Relabeling.inverse, p.backward_forward]

theorem relabelTriple_inverse_right (p : Orbit.Relabeling) (t : TripleV 8) :
    relabelTriple p (relabelTriple p.inverse t) = t := by
  apply eq_of_has1_iff
  intro i
  simp only [has1_relabelTriple_backward, Orbit.Relabeling.inverse, p.forward_backward]

theorem T8_reindex (p : Orbit.Relabeling) : (T8.map (relabelTriple p)).Perm T8 := by
  have hnd : (T8.map (relabelTriple p)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact T8_nodup.imp (fun hne heq => hne (by
      simpa only [relabelTriple_inverse] using congrArg (relabelTriple p.inverse) heq))
  apply (List.perm_ext_iff_of_nodup hnd T8_nodup).mpr
  intro t
  exact ⟨fun _ => T8_full t, fun _ =>
    List.mem_map.mpr ⟨relabelTriple p.inverse t, T8_full _, relabelTriple_inverse_right p t⟩⟩

end Kneser3.KG83.Katona
