import Canon.Topology.Knot.Khovanov.Cube

noncomputable section

namespace Khovanov

open CategoryTheory

variable (k : Type*) [CommRing k] {I : Type*} [DecidableEq I]

/-- `x ↦ ax : o(L) → o(La)` for `a ∉ L`: put `a` in front as the first element.
See more: Khovanov, A functor-valued invariant of tangles, §3.3, unnumbered.
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
def TotalOrdering.prepend {L : Finset I} {a : I} (ha : a ∉ L) (x : TotalOrdering L) :
    TotalOrdering (insert a L) :=
  ⟨a :: x.1, List.nodup_cons.2 ⟨fun h => ha (by rw [← x.2.2]; exact List.mem_toFinset.2 h),
    x.2.1⟩, by rw [List.toFinset_cons, x.2.2]⟩

/-- `x ↦ x.reverse : o(L) → o(L)`: the same elements in the opposite order.
See more: Khovanov, A categorification of the Jones polynomial, §3.3, unnumbered, (32).
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
def TotalOrdering.reverse {L : Finset I} (x : TotalOrdering L) : TotalOrdering L :=
  ⟨x.1.reverse, List.nodup_reverse.2 x.2.1, by rw [List.toFinset_reverse, x.2.2]⟩

/-- The `k`-linear map `E(L) → E(La)` induced by `x ↦ ax` (`a` put first, no sign), the
convention of the functor-valued tangles paper.
See more: Khovanov, A functor-valued invariant of tangles, §3.3, unnumbered.
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
def orientationMapPrepend (L : Finset I) (a : I) (ha : a ∉ L) :
    OrientationModule k L →ₗ[k] OrientationModule k (insert a L) :=
  (Submodule.span k (orientationRel k L)).liftQ ((Submodule.span k _).mkQ ∘ₗ
    Finsupp.lmapDomain k k (TotalOrdering.prepend ha)) (by
      rw [Submodule.span_le]
      rintro _ ⟨x, y, l₁, l₂, u, w, hx, hy, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨_, _, a :: l₁, l₂, u, w,
        by simp only [TotalOrdering.prepend, hx, List.cons_append],
        by simp only [TotalOrdering.prepend, hy, List.cons_append], rfl⟩)

/-- The `k`-linear map `E(L) → E(L)` induced by reversing each ordering.
See more: Khovanov, A categorification of the Jones polynomial, §3.3, unnumbered, (32).
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
def orientationReverse (L : Finset I) : OrientationModule k L →ₗ[k] OrientationModule k L :=
  (Submodule.span k (orientationRel k L)).liftQ ((Submodule.span k _).mkQ ∘ₗ
    Finsupp.lmapDomain k k TotalOrdering.reverse) (by
      rw [Submodule.span_le]
      rintro _ ⟨x, y, l₁, l₂, u, w, hx, hy, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨_, _, l₂.reverse, l₁.reverse, w, u,
        by simp [TotalOrdering.reverse, hx], by simp [TotalOrdering.reverse, hy], rfl⟩)

/-- A neighbouring transposition changes the sign of a generator of `E(L)`: if `Q` is `P` with
two neighbouring elements exchanged, then `[P] r = -([Q] r)`.
See more: Khovanov, A categorification of the Jones polynomial, §3.3, unnumbered, (32).
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
theorem mk_single_swap {L : Finset I} (P Q : TotalOrdering L) (r : k) (l₁ l₂ : List I)
    (u w : I) (hP : P.1 = l₁ ++ u :: w :: l₂) (hQ : Q.1 = l₁ ++ w :: u :: l₂) :
    (Submodule.Quotient.mk (Finsupp.single P r) : OrientationModule k L) =
      -Submodule.Quotient.mk (Finsupp.single Q r) := by
  rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  simpa only [smul_add, Finsupp.smul_single_one] using Submodule.smul_mem _ r
    (Submodule.subset_span (R := k) (s := orientationRel k L) ⟨P, Q, l₁, l₂, u, w, hP, hQ, rfl⟩)

/-- Moving one element `a` from behind a block `m` to the front of it multiplies a generator of
`E(L)` by `(-1)^|m|`: `[l₁ m a] = (-1)^|m| [l₁ a m]`.
See more: Khovanov, A categorification of the Jones polynomial, §3.3, unnumbered, (32).
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
theorem mk_single_move {L : Finset I} (r : k) (a : I) (m : List I) :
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
    have h1 := ih (l₁ ++ [u]) P R (by rw [hP]; simp) (by simp [R])
    rw [h1, mk_single_swap k R Q r l₁ m u a rfl hQ, List.length_cons, pow_succ, mul_neg_one,
      neg_smul, smul_neg]

/-- Reversing a block `m` multiplies a generator of `E(L)` by `(-1)^(|m|(|m|-1)/2)`:
`[l₁ m.reverse] = (-1)^(|m|(|m|-1)/2) [l₁ m]`.
See more: Khovanov, A categorification of the Jones polynomial, §3.3, unnumbered, (32).
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
theorem mk_single_reverse {L : Finset I} (r : k) (m : List I) :
    ∀ (l₁ : List I) (P Q : TotalOrdering L), P.1 = l₁ ++ m.reverse → Q.1 = l₁ ++ m →
      (Submodule.Quotient.mk (Finsupp.single P r) : OrientationModule k L) =
        (-1 : k) ^ (m.length * (m.length - 1) / 2) •
          Submodule.Quotient.mk (Finsupp.single Q r) := by
  induction m with
  | nil =>
    intro l₁ P Q hP hQ
    obtain rfl : P = Q := Subtype.ext (by rw [hP, hQ, List.reverse_nil])
    rw [List.length_nil, Nat.zero_mul, Nat.zero_div, pow_zero, one_smul]
  | cons u m ih =>
    intro l₁ P Q hP hQ
    have hperm : (l₁ ++ u :: m.reverse).Perm P.1 := by
      rw [hP, List.reverse_cons, ← List.append_assoc]
      exact ((List.perm_append_singleton u (l₁ ++ m.reverse)).trans
        (List.perm_middle (l₁ := l₁) (l₂ := m.reverse) (a := u)).symm).symm
    let R : TotalOrdering L := ⟨l₁ ++ u :: m.reverse, hperm.nodup_iff.2 P.2.1,
      (List.toFinset_eq_of_perm _ _ hperm).trans P.2.2⟩
    have h1 := mk_single_move k r u m.reverse l₁ P R
      (by rw [hP, List.reverse_cons, List.append_assoc]) rfl
    have h2 := ih (l₁ ++ [u]) R Q (by simp [R]) (by rw [hQ]; simp)
    rw [h1, h2, smul_smul, ← pow_add, List.length_reverse, List.length_cons]
    congr 1
    rw [← Nat.choose_two_right, ← Nat.choose_two_right, Nat.choose_succ_succ,
      Nat.choose_one_right]

/-- The dictionary in the first form: the module's map `E(L) → E(La)`, induced by `x ↦ xa`, is
`(-1)^|L|` times the map induced by `x ↦ ax`.
See more: Khovanov, A categorification of the Jones polynomial, §3.3, unnumbered, (32).
See more: Khovanov, A functor-valued invariant of tangles, §3.3, unnumbered.
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
theorem orientationMap_eq_neg_one_pow_smul_prepend (L : Finset I) (a : I) (ha : a ∉ L) :
    orientationMap k L a ha = (-1 : k) ^ L.card • orientationMapPrepend k L a ha := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun x r => ?_)
  simp only [LinearMap.comp_apply, LinearMap.smul_comp, LinearMap.smul_apply,
    Submodule.mkQ_apply, orientationMap, orientationMapPrepend, Submodule.liftQ_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hcard : L.card = x.1.length := by
    have h := List.toFinset_card_of_nodup x.2.1
    rwa [x.2.2] at h
  rw [hcard]
  exact mk_single_move k r a x.1 [] (x.append ha) (x.prepend ha) rfl rfl

/-- Reversal of orderings acts on `E(L)` as the scalar `(-1)^(|L|(|L|-1)/2)`.
See more: Khovanov, A categorification of the Jones polynomial, §3.3, unnumbered, (32).
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
theorem orientationReverse_eq_smul_id (L : Finset I) :
    orientationReverse k L = (-1 : k) ^ (L.card * (L.card - 1) / 2) • LinearMap.id := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun x r => ?_)
  simp only [LinearMap.comp_apply, LinearMap.smul_comp, LinearMap.smul_apply,
    LinearMap.id_comp, Submodule.mkQ_apply, orientationReverse, Submodule.liftQ_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hcard : L.card = x.1.length := by
    have h := List.toFinset_card_of_nodup x.2.1
    rwa [x.2.2] at h
  rw [hcard]
  exact mk_single_reverse k r x.1 [] x.reverse x rfl rfl

/-- Reversal of orderings is an involution of `E(L)`, so a vertexwise isomorphism.
See more: Khovanov, A categorification of the Jones polynomial, §3.3, unnumbered, (32).
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
theorem orientationReverse_comp_self (L : Finset I) :
    orientationReverse k L ∘ₗ orientationReverse k L = LinearMap.id := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun x r => ?_)
  simp only [LinearMap.comp_apply, LinearMap.id_comp, Submodule.mkQ_apply, orientationReverse,
    Submodule.liftQ_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 2
  exact Subtype.ext (List.reverse_reverse x.1)

/-- Reversal of orderings carries the module's map (`x ↦ xa`) to the map `x ↦ ax`, with no
sign: `rev ∘ (x ↦ xa) = (x ↦ ax) ∘ rev` as maps `E(L) → E(La)`.
See more: Khovanov, A categorification of the Jones polynomial, §3.3, unnumbered, (32).
See more: Khovanov, A functor-valued invariant of tangles, §3.3, unnumbered.
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
theorem orientationReverse_comp_orientationMap (L : Finset I) (a : I) (ha : a ∉ L) :
    orientationReverse k (insert a L) ∘ₗ orientationMap k L a ha =
      orientationMapPrepend k L a ha ∘ₗ orientationReverse k L := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun x r => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, orientationReverse, orientationMap,
    orientationMapPrepend, Submodule.liftQ_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  congr 2
  exact Subtype.ext (by simp [TotalOrdering.reverse, TotalOrdering.append,
    TotalOrdering.prepend])

variable (I) in
/-- The skew `I`-cube with vertices `E(L)` and structure maps induced by `x ↦ ax`, the
convention of the functor-valued tangles paper.
See more: Khovanov, A functor-valued invariant of tangles, §3.3, unnumbered.
Catalogue: qt-def-the-orientation-skew-cube-e-i. -/
def orientationCubePrepend : SkewCube I (ModuleCat k) where
  obj L := ModuleCat.of k (OrientationModule k L)
  map L a ha := ModuleCat.ofHom (orientationMapPrepend k L a ha)
  anticomm L a b ha hb hab hba := by
    have tr : ∀ (L₁ L₂ : Finset I) (h : L₁ = L₂) (x : TotalOrdering L₁) (r : k),
        (eqToHom (congrArg (fun L => ModuleCat.of k (OrientationModule k L)) h)).hom
          (Submodule.Quotient.mk (Finsupp.single x r)) =
        Submodule.Quotient.mk (Finsupp.single ⟨x.1, h ▸ x.2⟩ r) := by
      intro _ _ h _ _; subst h; rfl
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun x r => ?_))
    simp only [LinearMap.comp_apply, ModuleCat.hom_add, ModuleCat.hom_zero, ModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.zero_apply, Submodule.mkQ_apply, ModuleCat.hom_ofHom,
      orientationMapPrepend, Submodule.liftQ_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rw [tr _ _ (Finset.insert_comm a b L) ((x.prepend hb).prepend hba) r,
      mk_single_swap k ((x.prepend ha).prepend hab)
        ⟨((x.prepend hb).prepend hba).1, Finset.insert_comm a b L ▸ ((x.prepend hb).prepend hba).2⟩
        r [] x.1 b a rfl rfl, neg_add_cancel]

end Khovanov
