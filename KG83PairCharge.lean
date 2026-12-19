import KG83ZeroDegree
import KG83Roots

namespace Kneser3.KG83

open Katona

private theorem pairCharge_listSize (xs : List (TripleV 8)) (hn : xs.Nodup) :
    size (KG3 8) (fun x => x ∈ xs) = (xs.length : Int) := by
  induction xs with
  | nil =>
    unfold size
    change tot (KG3 8).vs (fun x => bit (x ∈ ([] : List (TripleV 8)))) = (0 : Int)
    rw [← tzero (KG3 8).vs]
    exact teq (fun x => by simp)
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hn
    have split (x : TripleV 8) :
        bit (x ∈ a :: xs) = bit (x = a) + bit (x ∈ xs) := by
      by_cases h : x = a
      · subst x
        simp [ha]
      · simp [h]
    unfold size at *
    rw [show (fun x => bit (x ∈ a :: xs)) =
      (fun x => bit (x = a) + bit (x ∈ xs)) from funext split]
    rw [tadd, single a (KG3 8).nodup ((KG3 8).full a), ih hxs]
    simp [List.length_cons, Int.natCast_add, Int.add_comm]

private theorem pairCharge_two_le_tot {L : List (TripleV 8)} (hn : L.Nodup)
    {x y : TripleV 8} (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L)
    (f : TripleV 8 → Int) (h0 : ∀ z, 0 ≤ f z)
    (h1 : 1 ≤ f x) (h2 : 1 ≤ f y) :
    2 ≤ tot L f := by
  calc
    2 = tot L (fun z => bit (z = x) + bit (z = y)) := by
      rw [tadd, single x hn hx, single y hn hy]
      decide
    _ ≤ tot L f := by
      apply tle
      intro z
      by_cases hzx : z = x
      · subst z
        simpa [hxy] using h1
      · by_cases hzy : z = y
        · subst z
          simpa [hzx] using h2
        · simpa [hzx, hzy] using h0 z

/-- Two shared labels on the leaves of a zero path force two extra chips. -/
theorem no_two_overlap_zero
    (D : Divisor (TripleV 8)) (hD : Effective D) (hR : RankOne (KG3 8) D)
    (hdeg : deg (KG3 8) D ≤ 34)
    (hsmall : ∀ F : Side (TripleV 8), 0 < size (KG3 8) F → size (KG3 8) F ≤ 4 →
      ¬ Effective (fire (KG3 8) D (ones F)))
    {a b c : TripleV 8} (path : Root3 (fun x => D x = 0) a b c)
    (p : Orbit.Relabeling)
    (ha : relabelTriple p a = t8 3 4 5)
    (hb : relabelTriple p b = t8 0 1 2)
    (hc : relabelTriple p c = t8 3 4 6) : False := by
  classical
  have hcount := (zero_degree_and_count D hD hR hdeg hsmall).2
  obtain ⟨_, hac, _, hab, hbc, _, _⟩ := path
  let C : Side (TripleV 8) := fun x => x = b ∨ x = a ∨ x = c
  let e : EggCert (TripleV 8) := ⟨b, [(a, b), (c, b)]⟩
  have ecb := ((KG3 8).symm c b).trans hbc.2.2
  have hchain : chainOK (KG3 8) [e.root] e.rest = true := by
    simp [e, chainOK, hab.2.2, ecb]
  have hC : Egg (KG3 8) C := by
    have he : eggSide e = C := by
      funext x
      apply propext
      simp [C, eggSide, eggMembers, e]
    rw [← he]
    exact egg_of_cert (KG3 8) e hchain
  have hzero : ∀ x, C x → D x = 0 := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hab.2.1
    · exact hab.1
    · exact hbc.2.1
  obtain ⟨F, hsub, hfire, hsize, _⟩ :=
    exists_small_complement_of_zero_egg D C hD hR hdeg hsmall hC hzero
  let S := outside F
  have sa : S a := hsub a (Or.inr (Or.inl rfl))
  have sb : S b := hsub b (Or.inl rfl)
  have sc : S c := hsub c (Or.inr (Or.inr rfl))
  have hlegal : Effective (fire (KG3 8) D (ones (outside S))) := by
    have he : outside S = F := by
      funext x
      exact propext ⟨fun h => Classical.byContradiction h, fun h hn => hn h⟩
    rwa [he]

  let unlabel := relabelTriple p.inverse
  have label (x : TripleV 8) : relabelTriple p (unlabel x) = x :=
    relabelTriple_inverse_right p x
  have ua : unlabel (t8 3 4 5) = a := by
    rw [← ha]
    exact relabelTriple_inverse p a
  have ub : unlabel (t8 0 1 2) = b := by
    rw [← hb]
    exact relabelTriple_inverse p b
  have uc : unlabel (t8 3 4 6) = c := by
    rw [← hc]
    exact relabelTriple_inverse p c
  have atMostOne {u v : TripleV 8}
      (hn : [t8 3 4 5, t8 0 1 2, t8 3 4 6, u, v].Nodup)
      (hu : S (unlabel u)) (hv : S (unlabel v)) : False := by
    let xs := [t8 3 4 5, t8 0 1 2, t8 3 4 6, u, v]
    have hnd : (xs.map unlabel).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact hn.imp (fun hne heq => hne (by
        simpa only [label] using congrArg (relabelTriple p) heq))
    have hle : size (KG3 8) (fun x => x ∈ xs.map unlabel) ≤ size (KG3 8) S := by
      apply size_mono
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · simpa only [ua] using sa
      · simpa only [ub] using sb
      · simpa only [uc] using sc
      · exact hu
      · exact hv
    rw [pairCharge_listSize _ hnd] at hle
    have hfive : ((xs.map unlabel).length : Int) = 5 := by
      simp [xs]
    change size (KG3 8) S ≤ 4 at hsize
    omega

  have pay {u : TripleV 8} (hu : outside S (unlabel u))
      (hua : disj3 u (t8 3 4 5) = true) (huc : disj3 u (t8 3 4 6) = true) :
      1 ≤ max 0 (D (unlabel u) - 1) := by
    have ea : (KG3 8).edge (unlabel u) a = true := by
      change disj3 (unlabel u) a = true
      rw [← disj3_relabelTriple p (unlabel u) a, label, ha]
      exact hua
    have ec : (KG3 8).edge (unlabel u) c = true := by
      change disj3 (unlabel u) c = true
      rw [← disj3_relabelTriple p (unlabel u) c, label, hc]
      exact huc
    have hn : 2 ≤ neighborsIn S (unlabel u) := by
      unfold neighborsIn
      apply pairCharge_two_le_tot (KG3 8).nodup hac ((KG3 8).full a) ((KG3 8).full c)
      · intro x
        by_cases hx : S x <;> cases he : (KG3 8).edge (unlabel u) x <;>
          simp [hx, adj, he]
      · simp [adj, ea, sa]
      · simp [adj, ec, sc]
    have hp := neighborsIn_le_of_legal_outside D S hlegal (unlabel u) hu
    omega

  have impossible {u v : TripleV 8} (hne : u ≠ v)
      (hu : 1 ≤ max 0 (D (unlabel u) - 1))
      (hv : 1 ≤ max 0 (D (unlabel v) - 1)) : False := by
    have huv : unlabel u ≠ unlabel v := by
      intro he
      apply hne
      simpa only [label] using congrArg (relabelTriple p) he
    have hlow : 2 ≤ excess D :=
      pairCharge_two_le_tot (KG3 8).nodup huv ((KG3 8).full _) ((KG3 8).full _)
        (fun x => max 0 (D x - 1)) (fun _ => Int.le_max_left _ _) hu hv
    have hex := excess_eq_degree_add_zeroCount_sub_56 D hD
    omega

  by_cases h017 : S (unlabel (t8 0 1 7))
  · have h027 : outside S (unlabel (t8 0 2 7)) :=
      fun h => atMostOne (by decide) h017 h
    have h127 : outside S (unlabel (t8 1 2 7)) :=
      fun h => atMostOne (by decide) h017 h
    exact impossible (by decide) (pay h027 (by decide) (by decide))
      (pay h127 (by decide) (by decide))
  · by_cases h027 : S (unlabel (t8 0 2 7))
    · have h127 : outside S (unlabel (t8 1 2 7)) :=
        fun h => atMostOne (by decide) h027 h
      exact impossible (by decide) (pay h017 (by decide) (by decide))
        (pay h127 (by decide) (by decide))
    · exact impossible (by decide) (pay h017 (by decide) (by decide))
        (pay h027 (by decide) (by decide))

end Kneser3.KG83
