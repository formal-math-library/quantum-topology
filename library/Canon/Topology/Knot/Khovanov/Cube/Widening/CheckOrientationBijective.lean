import Canon.Topology.Knot.Khovanov.Cube


universe u v

namespace Khovanov

namespace OrientationBijective

variable (k : Type u) [CommRing k] {I : Type v} [DecidableEq I]

def eraseOrdering {L : Finset I} {a : I} (ha : a ∉ L) (y : TotalOrdering (insert a L)) :
    TotalOrdering L :=
  ⟨y.1.erase a, y.2.1.erase a, by
    ext b
    rw [List.mem_toFinset, y.2.1.mem_erase_iff, ← List.mem_toFinset, y.2.2, Finset.mem_insert]
    constructor
    · rintro ⟨hb, h | h⟩
      · exact absurd h hb
      · exact h
    · intro h
      exact ⟨fun e => ha (e ▸ h), Or.inr h⟩⟩

def afterCount (a : I) (l : List I) : ℕ := l.length - 1 - l.idxOf a

theorem erase_spec {L : Finset I} {a : I} (ha : a ∉ L) (y : TotalOrdering (insert a L))
    (p s : List I) (h : y.1 = p ++ a :: s) :
    (eraseOrdering ha y).1 = p ++ s ∧ afterCount a y.1 = s.length := by
  have hn := y.2.1
  rw [h] at hn
  have hp : a ∉ p := fun hp => (List.nodup_cons.1 (List.nodup_middle.1 hn)).1
    (List.mem_append_left _ hp)
  constructor
  · show y.1.erase a = _
    rw [h, List.erase_append_right _ hp, List.erase_cons_head]
  · unfold afterCount
    rw [h, List.idxOf_append_of_notMem hp, List.idxOf_cons_self]
    simp only [List.length_append, List.length_cons]
    omega

noncomputable def invGen {L : Finset I} {a : I} (ha : a ∉ L) (y : TotalOrdering (insert a L)) :
    OrientationModule k L :=
  (-1 : k) ^ afterCount a y.1 • Submodule.Quotient.mk (Finsupp.single (eraseOrdering ha y) 1)

theorem invGen_add_invGen {L : Finset I} {a : I} (ha : a ∉ L) (x y : TotalOrdering (insert a L))
    (l₁ l₂ : List I) (u w : I) (hx : x.1 = l₁ ++ u :: w :: l₂) (hy : y.1 = l₁ ++ w :: u :: l₂) :
    invGen k ha x + invGen k ha y = 0 := by
  have hmem : a ∈ x.1 := by
    rw [← List.mem_toFinset, x.2.2]
    exact Finset.mem_insert_self a L
  rw [hx] at hmem
  simp only [List.mem_append, List.mem_cons] at hmem
  rcases hmem with h | h | h | h
  · obtain ⟨p, s, rfl⟩ := List.append_of_mem h
    obtain ⟨ex, cx⟩ := erase_spec ha x p (s ++ u :: w :: l₂)
      (by rw [hx]; simp only [List.append_assoc, List.cons_append])
    obtain ⟨ey, cy⟩ := erase_spec ha y p (s ++ w :: u :: l₂)
      (by rw [hy]; simp only [List.append_assoc, List.cons_append])
    have hrel : Finsupp.single (eraseOrdering ha x) (1 : k) + Finsupp.single (eraseOrdering ha y) 1
        ∈ Submodule.span k (orientationRel k L) :=
      Submodule.subset_span ⟨_, _, p ++ s, l₂, u, w,
        by rw [ex]; simp only [List.append_assoc], by rw [ey]; simp only [List.append_assoc], rfl⟩
    have hlen : (s ++ w :: u :: l₂).length = (s ++ u :: w :: l₂).length := by
      simp only [List.length_append, List.length_cons]
    rw [invGen, invGen, cx, cy, hlen, ← smul_add, ← Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero _).2 hrel, smul_zero]
  · rw [← h] at hx hy
    obtain ⟨ex, cx⟩ := erase_spec ha x l₁ (w :: l₂) hx
    obtain ⟨ey, cy⟩ := erase_spec ha y (l₁ ++ [w]) l₂
      (by rw [hy]; simp only [List.append_assoc, List.cons_append, List.nil_append])
    have he : eraseOrdering ha x = eraseOrdering ha y := Subtype.ext (by
      rw [ex, ey]; simp only [List.append_assoc, List.cons_append, List.nil_append])
    rw [invGen, invGen, cx, cy, he, List.length_cons, pow_succ, mul_neg_one, neg_smul,
      neg_add_cancel]
  · rw [← h] at hx hy
    obtain ⟨ex, cx⟩ := erase_spec ha x (l₁ ++ [u]) l₂
      (by rw [hx]; simp only [List.append_assoc, List.cons_append, List.nil_append])
    obtain ⟨ey, cy⟩ := erase_spec ha y l₁ (u :: l₂) hy
    have he : eraseOrdering ha x = eraseOrdering ha y := Subtype.ext (by
      rw [ex, ey]; simp only [List.append_assoc, List.cons_append, List.nil_append])
    rw [invGen, invGen, cx, cy, he, List.length_cons, pow_succ, mul_neg_one, neg_smul,
      add_neg_cancel]
  · obtain ⟨p, s, rfl⟩ := List.append_of_mem h
    obtain ⟨ex, cx⟩ := erase_spec ha x (l₁ ++ u :: w :: p) s
      (by rw [hx]; simp only [List.append_assoc, List.cons_append])
    obtain ⟨ey, cy⟩ := erase_spec ha y (l₁ ++ w :: u :: p) s
      (by rw [hy]; simp only [List.append_assoc, List.cons_append])
    have hrel : Finsupp.single (eraseOrdering ha x) (1 : k) + Finsupp.single (eraseOrdering ha y) 1
        ∈ Submodule.span k (orientationRel k L) :=
      Submodule.subset_span ⟨_, _, l₁, p ++ s, u, w,
        by rw [ex]; simp only [List.append_assoc, List.cons_append],
        by rw [ey]; simp only [List.append_assoc, List.cons_append], rfl⟩
    rw [invGen, invGen, cx, cy, ← smul_add, ← Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero _).2 hrel, smul_zero]

noncomputable def orientationMapInv (L : Finset I) (a : I) (ha : a ∉ L) :
    OrientationModule k (insert a L) →ₗ[k] OrientationModule k L :=
  (Submodule.span k (orientationRel k (insert a L))).liftQ
    (Finsupp.linearCombination k (invGen k ha)) (by
      rw [Submodule.span_le]
      rintro _ ⟨x, y, l₁, l₂, u, w, hx, hy, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
        one_smul]
      exact invGen_add_invGen k ha x y l₁ l₂ u w hx hy)

theorem mk_single_move_last {L : Finset I} (r : k) (a : I) (m : List I) :
    ∀ (l₁ : List I) (P Q : TotalOrdering L), P.1 = l₁ ++ m ++ [a] → Q.1 = l₁ ++ a :: m →
      (Submodule.Quotient.mk (Finsupp.single P r) : OrientationModule k L) =
        (-1 : k) ^ m.length • Submodule.Quotient.mk (Finsupp.single Q r) := by
  induction m with
  | nil =>
    intro l₁ P Q hP hQ
    obtain rfl : P = Q := Subtype.ext (by rw [hP, hQ, List.append_nil])
    rw [List.length_nil, pow_zero, one_smul]
  | cons u m ih =>
    intro l₁ P Q hP hQ
    have hperm : (l₁ ++ u :: a :: m).Perm Q.1 := hQ ▸ (List.Perm.swap a u m).append_left l₁
    let R : TotalOrdering L := ⟨l₁ ++ u :: a :: m, hperm.nodup_iff.2 Q.2.1,
      (List.toFinset_eq_of_perm _ _ hperm).trans Q.2.2⟩
    have h1 := ih (l₁ ++ [u]) P R
      (by rw [hP]; simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by show l₁ ++ u :: a :: m = _; simp only [List.append_assoc, List.singleton_append])
    have h2 : (Submodule.Quotient.mk (Finsupp.single R r) : OrientationModule k L) =
        -Submodule.Quotient.mk (Finsupp.single Q r) := by
      rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
      simpa only [smul_add, Finsupp.smul_single_one] using Submodule.smul_mem _ r
        (Submodule.subset_span (R := k) (s := orientationRel k L)
          ⟨R, Q, l₁, m, u, a, rfl, hQ, rfl⟩)
    rw [h1, h2, List.length_cons, pow_succ, mul_neg_one, neg_smul, smul_neg]

theorem orientationMap_mk_single (L : Finset I) (a : I) (ha : a ∉ L) (x : TotalOrdering L)
    (r : k) :
    orientationMap k L a ha (Submodule.Quotient.mk (Finsupp.single x r)) =
      Submodule.Quotient.mk (Finsupp.single (x.append ha) r) := by
  simp only [orientationMap, Submodule.liftQ_apply, LinearMap.comp_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Submodule.mkQ_apply]

theorem orientationMapInv_mk_single (L : Finset I) (a : I) (ha : a ∉ L)
    (y : TotalOrdering (insert a L)) (r : k) :
    orientationMapInv k L a ha (Submodule.Quotient.mk (Finsupp.single y r)) =
      r • invGen k ha y := by
  simp only [orientationMapInv, Submodule.liftQ_apply, Finsupp.linearCombination_single]

theorem orientationMapInv_comp (L : Finset I) (a : I) (ha : a ∉ L) :
    orientationMapInv k L a ha ∘ₗ orientationMap k L a ha = LinearMap.id := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun x r => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply,
    orientationMap_mk_single, orientationMapInv_mk_single]
  obtain ⟨ex, cx⟩ := erase_spec ha (x.append ha) x.1 [] rfl
  have he : eraseOrdering ha (x.append ha) = x := Subtype.ext (by rw [ex, List.append_nil])
  rw [invGen, cx, he, List.length_nil, pow_zero, one_smul, ← Submodule.Quotient.mk_smul,
    Finsupp.smul_single_one]

theorem orientationMap_comp_inv (L : Finset I) (a : I) (ha : a ∉ L) :
    orientationMap k L a ha ∘ₗ orientationMapInv k L a ha = LinearMap.id := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun y r => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply,
    orientationMapInv_mk_single]
  have hmem : a ∈ y.1 := by
    rw [← List.mem_toFinset, y.2.2]
    exact Finset.mem_insert_self a L
  obtain ⟨p, s, hps⟩ := List.append_of_mem hmem
  obtain ⟨ey, cy⟩ := erase_spec ha y p s hps
  have hmove := mk_single_move_last k 1 a s p ((eraseOrdering ha y).append ha) y
    (by show (eraseOrdering ha y).1 ++ [a] = _; rw [ey]) hps
  rw [invGen, cy, map_smul, map_smul, orientationMap_mk_single, hmove,
    smul_smul ((-1 : k) ^ s.length) ((-1 : k) ^ s.length), ← mul_pow, mul_neg_one, neg_neg,
    one_pow, one_smul, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]

end OrientationBijective

theorem orientationMap_bijective (k : Type u) [CommRing k] {I : Type v} [DecidableEq I]
    (L : Finset I) (a : I) (ha : a ∉ L) :
    Function.Bijective ⇑(Khovanov.orientationMap k L a ha) :=
  Function.bijective_iff_has_inverse.2 ⟨OrientationBijective.orientationMapInv k L a ha,
    fun x => LinearMap.congr_fun (OrientationBijective.orientationMapInv_comp k L a ha) x,
    fun y => LinearMap.congr_fun (OrientationBijective.orientationMap_comp_inv k L a ha) y⟩

end Khovanov
