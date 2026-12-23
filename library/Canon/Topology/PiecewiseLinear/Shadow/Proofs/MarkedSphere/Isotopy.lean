/-
Piecewise-linear isotopies of compact polyhedra relative to marked sets.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse

/-!
# Piecewise-linear isotopies fixing a marked set

A family on a set `S` is a map `H` of `S × [0, 1]` to `S` whose graph `(x, t) ↦ (H (x, t), t)` is a
piecewise-affine bijection of `S × [0, 1]` onto itself.  A self-map of `S` is isotopic to the
identity relative to a set `A` when it is the end of a family which starts at the identity and
keeps the points of `A`.  For a finite union of compact convex sets these maps are closed under
composition and inverses, and they may be carried to another set and extended by the identity.

## Main definitions

* `Canon.MarkedSphere.IsConvexUnion`: finite unions of compact convex sets.
* `Canon.MarkedSphere.IsFamily`: families of piecewise-affine bijections.
* `Canon.MarkedSphere.IsotopicToId`: ends of families from the identity fixing a marked set.
-/

noncomputable section

open Set Topology Function

namespace Canon.MarkedSphere

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {S T A : Set E} {f g : E → E}

/-- The set is a union of finitely many compact convex sets. -/
def IsConvexUnion (S : Set E) : Prop :=
  ∃ (n : ℕ) (C : Fin n → Set E), (∀ i, Convex ℝ (C i)) ∧ (∀ i, IsCompact (C i)) ∧ S = ⋃ i, C i

/-- A compact convex set is such a union. -/
theorem IsConvexUnion.of_convex (h : Convex ℝ S) (hc : IsCompact S) : IsConvexUnion S :=
  ⟨1, fun _ ↦ S, fun _ ↦ h, fun _ ↦ hc, (iUnion_const S).symm⟩

/-- Such a union is compact. -/
theorem IsConvexUnion.isCompact (h : IsConvexUnion S) : IsCompact S := by
  obtain ⟨n, C, -, hc, rfl⟩ := h
  exact isCompact_iUnion hc

/-- The product with a segment is such a union. -/
theorem IsConvexUnion.prod_Icc (h : IsConvexUnion S) (a b : ℝ) :
    IsConvexUnion (S ×ˢ Icc a b) := by
  obtain ⟨n, C, hC, hc, rfl⟩ := h
  exact ⟨n, fun i ↦ C i ×ˢ Icc a b, fun i ↦ (hC i).prod (convex_Icc a b),
    fun i ↦ (hc i).prod isCompact_Icc, iUnion_prod_const⟩

/-- A piecewise-affine bijection of such a union has a piecewise-affine inverse. -/
theorem IsConvexUnion.exists_inverse [FiniteDimensional ℝ F] (h : IsConvexUnion S)
    {t : Set F} {φ : E → F} (hφ : IsPiecewiseAffineBijOn φ S t) :
    ∃ ψ, IsPiecewiseAffineBijOn ψ t S ∧ InvOn ψ φ S t := by
  obtain ⟨n, C, hC, hc, hS⟩ := h
  exact Ends.exists_symm hC hc hS hφ

/-- The graph of a family of maps over the segment. -/
def levelMap (H : E × ℝ → E) (z : E × ℝ) : E × ℝ :=
  (H z, z.2)

/-- A family of piecewise-affine bijections of `S`. -/
def IsFamily (S : Set E) (H : E × ℝ → E) : Prop :=
  IsPiecewiseAffineBijOn (levelMap H) (S ×ˢ Icc 0 1) (S ×ˢ Icc 0 1)

/-- The map is the end of a family which starts at the identity and keeps the points of `A`. -/
def IsotopicToId (S A : Set E) (f : E → E) : Prop :=
  ∃ H, IsFamily S H ∧ (∀ x ∈ S, H (x, 0) = x) ∧ (∀ x ∈ S, H (x, 1) = f x) ∧
    ∀ a ∈ A ∩ S, ∀ t ∈ Icc (0 : ℝ) 1, H (a, t) = a

/-- A piecewise-affine map with bijective levels is a family. -/
theorem IsFamily.of_levels {H : E × ℝ → E} (hpl : IsPiecewiseAffineOn H (S ×ˢ Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, BijOn (fun x ↦ H (x, t)) S S) : IsFamily S H := by
  refine ⟨hpl.prodMk (isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _), ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨(hb t ht).mapsTo hx, ht⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨y, u⟩ ⟨hy, -⟩ he
    obtain ⟨he₁, rfl : t = u⟩ := Prod.mk.inj he
    exact Prod.ext ((hb t ht).injOn hx hy he₁) rfl
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    obtain ⟨x, hx, hxy⟩ := (hb t ht).surjOn hy
    exact ⟨(x, t), ⟨hx, ht⟩, Prod.ext hxy rfl⟩

namespace IsFamily

variable {H G : E × ℝ → E}

/-- A family is piecewise affine. -/
theorem isPiecewiseAffineOn (h : IsFamily S H) : IsPiecewiseAffineOn H (S ×ˢ Icc 0 1) :=
  (isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap univ).comp
      (IsPiecewiseAffineBijOn.isPiecewiseAffineOn h) (mapsTo_univ _ _)

/-- The levels of a family are bijections. -/
theorem bijOn_level (h : IsFamily S H) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    BijOn (fun x ↦ H (x, t)) S S := by
  refine ⟨fun x hx ↦ (h.bijOn.mapsTo (mk_mem_prod hx ht)).1, fun x hx y hy he ↦ ?_, fun y hy ↦ ?_⟩
  · exact (Prod.mk.inj (h.bijOn.injOn (mk_mem_prod hx ht) (mk_mem_prod hy ht)
      (show levelMap H (x, t) = levelMap H (y, t) from Prod.ext he rfl))).1
  · obtain ⟨⟨x, u⟩, ⟨hx, -⟩, he⟩ := h.bijOn.surjOn (mk_mem_prod hy ht)
    obtain ⟨he₁, rfl : u = t⟩ := Prod.mk.inj he
    exact ⟨x, hx, he₁⟩

/-- A level of a family is piecewise affine. -/
theorem isPiecewiseAffineBijOn_level (h : IsFamily S H) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsPiecewiseAffineBijOn (fun x ↦ H (x, t)) S S := by
  refine ⟨(h.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
    ((ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E t)) S) fun x hx ↦ ?_).congr
      fun x _ ↦ rfl, h.bijOn_level ht⟩
  exact mk_mem_prod hx ht

/-- Families compose level by level. -/
theorem comp (h : IsFamily S H) (h' : IsFamily S G) :
    IsFamily S (fun z ↦ H (G z, z.2)) :=
  (IsPiecewiseAffineBijOn.comp h h').congr fun _ _ ↦ rfl

/-- A piecewise-affine bijection is a family which does not move. -/
theorem const (hf : IsPiecewiseAffineBijOn f S S) : IsFamily S (fun z ↦ f z.1) := by
  refine .of_levels (hf.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) ?_) fun t _ ↦ hf.bijOn
  rintro ⟨x, t⟩ ⟨hx, -⟩
  exact hx

/-- A family may be read backwards or along a part of the segment. -/
theorem reparam (h : IsFamily S H) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsFamily S (fun z ↦ H (z.1, a + z.2 * (b - a))) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ha hb ht
    rwa [smul_eq_mul] at this
  refine .of_levels (h.isPiecewiseAffineOn.comp ?_ fun z hz ↦ mk_mem_prod hz.1 (hmem _ hz.2))
    fun t ht ↦ h.bijOn_level (hmem t ht)
  refine (isPiecewiseAffineOn_continuousAffineMap
    ((ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ (E × ℝ) a +
        (b - a) • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)) _).congr fun z _ ↦ ?_
  simp [mul_comm]

/-- The levelwise inverses of a family form a family. -/
theorem exists_inverse [FiniteDimensional ℝ E] (hS : IsConvexUnion S) (h : IsFamily S H) :
    ∃ K, IsFamily S K ∧ ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      K (H (x, t), t) = x ∧ H (K (x, t), t) = x := by
  obtain ⟨Φ, hΦ, hinv⟩ := (hS.prod_Icc 0 1).exists_inverse h
  have hlev : ∀ z ∈ S ×ˢ Icc (0 : ℝ) 1, (Φ z).2 = z.2 ∧ H (Φ z) = z.1 := fun z hz ↦
    ⟨(congrArg Prod.snd (hinv.2 hz) :), (congrArg Prod.fst (hinv.2 hz) :)⟩
  refine ⟨fun z ↦ (Φ z).1, hΦ.congr fun z hz ↦ Prod.ext rfl (hlev z hz).1.symm,
    fun x hx t ht ↦ ⟨?_, ?_⟩⟩
  · exact congrArg Prod.fst (hinv.1 (mk_mem_prod hx ht) : Φ (levelMap H (x, t)) = (x, t))
  · have h' := hlev _ (mk_mem_prod hx ht)
    convert h'.2 using 2
    exact Prod.ext rfl h'.1.symm

/-- A family is carried by a piecewise-affine bijection. -/
theorem transport {S' : Set F} {ψ : E → F} {ψ' : F → E} (h : IsFamily S H)
    (hψ : IsPiecewiseAffineBijOn ψ S S') (hψ' : IsPiecewiseAffineBijOn ψ' S' S) :
    IsFamily S' fun z ↦ ψ (H (ψ' z.1, z.2)) := by
  have hmaps : ∀ z ∈ S' ×ˢ Icc (0 : ℝ) 1, (ψ' z.1, z.2) ∈ S ×ˢ Icc (0 : ℝ) 1 := fun z hz ↦
    mk_mem_prod (hψ'.bijOn.mapsTo hz.1) hz.2
  refine .of_levels (hψ.isPiecewiseAffineOn.comp
    (h.isPiecewiseAffineOn.comp ((hψ'.isPiecewiseAffineOn.comp
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ F ℝ).toContinuousAffineMap _) fun z hz ↦ hz.1).prodMk
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ F ℝ).toContinuousAffineMap _)) hmaps) ?_)
    fun t ht ↦ hψ.bijOn.comp ((h.bijOn_level ht).comp hψ'.bijOn)
  intro z hz
  exact (h.bijOn.mapsTo (hmaps z hz)).1

/-- A family which rests on the frontier of a part extends by the identity. -/
theorem exists_extend {S' : Set E} (h : IsFamily S H) (hS : IsClosed S) (hT : IsClosed T)
    (hST : S ∪ T = S') (hrest : ∀ x ∈ S ∩ T, ∀ t ∈ Icc (0 : ℝ) 1, H (x, t) = x) :
    ∃ K, IsFamily S' K ∧ EqOn K H (S ×ˢ Icc 0 1) ∧
      ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, K (x, t) = x := by
  have hT' : IsFamily T fun z ↦ z.1 :=
    IsFamily.const (.of_affine (ContinuousAffineMap.id ℝ E) (bijOn_id T))
  have hmeet : ∀ z ∈ S ×ˢ Icc (0 : ℝ) 1 ∩ T ×ˢ Icc 0 1, levelMap H z = z := by
    rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hxT, -⟩
    exact Prod.ext (hrest x ⟨hx, hxT⟩ t ht) rfl
  obtain ⟨k, hk, hkH, hkid⟩ := IsPiecewiseAffineBijOn.exists_union (hS.prod isClosed_Icc)
    (hT.prod isClosed_Icc) h hT' (fun z hz ↦ hmeet z hz)
    fun z hz ↦ ⟨z, hz, hmeet z hz⟩
  rw [← union_prod, hST] at hk
  have hsnd : ∀ z ∈ S' ×ˢ Icc (0 : ℝ) 1, (k z).2 = z.2 := by
    rintro z ⟨hz, ht⟩
    rcases hST.ge hz with h | h
    · rw [hkH ⟨h, ht⟩]; rfl
    · rw [hkid ⟨h, ht⟩]; rfl
  exact ⟨fun z ↦ (k z).1, hk.congr fun z hz ↦ Prod.ext rfl (hsnd z hz).symm,
    fun z hz ↦ by simp only; rw [hkH hz]; rfl,
    fun x hx t ht ↦ by simp only; rw [hkid ⟨hx, ht⟩]; rfl⟩

/-- From a family, the end undone by the start is isotopic to the identity. -/
theorem isotopicToId (h : IsFamily S H) {b' : E → E} (hb' : IsPiecewiseAffineBijOn b' S S)
    (hinv : ∀ x ∈ S, b' (H (x, 0)) = x)
    (hA : ∀ a ∈ A ∩ S, ∀ t ∈ Icc (0 : ℝ) 1, H (a, t) = H (a, 0)) :
    IsotopicToId S A fun x ↦ b' (H (x, 1)) :=
  ⟨fun z ↦ b' (H z), ((const hb').comp h), hinv, fun _ _ ↦ rfl,
    fun a ha t ht ↦ by simp only; rw [hA a ha t ht, hinv a ha.2]⟩

end IsFamily

namespace IsotopicToId

/-- The identity. -/
theorem refl (S A : Set E) : IsotopicToId S A id :=
  ⟨fun z ↦ z.1, IsFamily.const (.of_affine (ContinuousAffineMap.id ℝ E) (bijOn_id S)),
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Only the values on the set matter. -/
theorem congr (h : IsotopicToId S A f) (he : EqOn g f S) : IsotopicToId S A g := by
  obtain ⟨H, hH, h0, h1, hA⟩ := h
  exact ⟨H, hH, h0, fun x hx ↦ (h1 x hx).trans (he hx).symm, hA⟩

/-- Fewer marked points. -/
theorem mono (h : IsotopicToId S A f) {B : Set E} (hB : B ∩ S ⊆ A) : IsotopicToId S B f := by
  obtain ⟨H, hH, h0, h1, hA⟩ := h
  exact ⟨H, hH, h0, h1, fun a ha ↦ hA a ⟨hB ha, ha.2⟩⟩

/-- It is a piecewise-affine bijection. -/
theorem isPiecewiseAffineBijOn (h : IsotopicToId S A f) : IsPiecewiseAffineBijOn f S S := by
  obtain ⟨H, hH, -, h1, -⟩ := h
  exact (hH.isPiecewiseAffineBijOn_level (right_mem_Icc.2 zero_le_one)).congr
    fun x hx ↦ (h1 x hx).symm

/-- It fixes the marked points. -/
theorem eq_self (h : IsotopicToId S A f) {a : E} (ha : a ∈ A) (haS : a ∈ S) : f a = a := by
  obtain ⟨H, -, -, h1, hA⟩ := h
  rw [← h1 a haS, hA a ⟨ha, haS⟩ 1 (right_mem_Icc.2 zero_le_one)]

/-- Compositions. -/
theorem comp (hg : IsotopicToId S A g) (hf : IsotopicToId S A f) :
    IsotopicToId S A (g ∘ f) := by
  obtain ⟨H, hH, h0, h1, hHA⟩ := hg
  obtain ⟨G, hG, g0, g1, hGA⟩ := hf
  refine ⟨_, hH.comp hG, fun x hx ↦ ?_, fun x hx ↦ ?_, fun a ha t ht ↦ ?_⟩
  · rw [g0 x hx, h0 x hx]
  · have hGx : G (x, 1) ∈ S :=
      (hG.bijOn_level (right_mem_Icc.2 zero_le_one)).mapsTo hx
    rw [h1 _ hGx, g1 x hx]
    rfl
  · rw [hGA a ha t ht, hHA a ha t ht]

/-- Inverses. -/
theorem symm [FiniteDimensional ℝ E] (hS : IsConvexUnion S) (hf : IsotopicToId S A f)
    (hg : LeftInvOn g f S) : IsotopicToId S A g := by
  obtain ⟨H, hH, h0, h1, hA⟩ := hf
  obtain ⟨K, hK, hKH⟩ := hH.exists_inverse hS
  refine ⟨K, hK, fun x hx ↦ ?_, fun x hx ↦ ?_, fun a ha t ht ↦ ?_⟩
  · have := (hKH x hx 0 (left_mem_Icc.2 zero_le_one)).1
    rwa [h0 x hx] at this
  · obtain ⟨y, hy, rfl⟩ := (hH.bijOn_level (right_mem_Icc.2 zero_le_one)).surjOn hx
    simp only
    rw [(hKH y hy 1 (right_mem_Icc.2 zero_le_one)).1, h1 y hy, hg hy]
  · have := (hKH a ha.2 t ht).1
    rwa [hA a ha t ht] at this

/-- An isotopy is carried by a piecewise-affine bijection. -/
theorem transport {S' : Set F} {ψ : E → F} {ψ' : F → E} {f' : F → F}
    (h : IsotopicToId S A f) (hψ : IsPiecewiseAffineBijOn ψ S S')
    (hψ' : IsPiecewiseAffineBijOn ψ' S' S) (hinv : InvOn ψ' ψ S S')
    (hf' : ∀ x ∈ S, f' (ψ x) = ψ (f x)) : IsotopicToId S' (ψ '' (A ∩ S)) f' := by
  obtain ⟨H, hH, h0, h1, hA⟩ := h
  refine ⟨fun z ↦ ψ (H (ψ' z.1, z.2)), hH.transport hψ hψ', fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · simp only
    rw [h0 _ (hψ'.bijOn.mapsTo hx), hinv.2 hx]
  · simp only
    rw [h1 _ (hψ'.bijOn.mapsTo hx), ← hf' _ (hψ'.bijOn.mapsTo hx), hinv.2 hx]
  · rintro _ ⟨⟨a, ha, rfl⟩, -⟩ t ht
    simp only
    rw [hinv.1 ha.2, hA a ha t ht]

/-- An isotopy of a part extends by the identity. -/
theorem extend {S' : Set E} (h : IsotopicToId S A f) (hS : IsClosed S) (hT : IsClosed T)
    (hST : S ∪ T = S') (hA : S ∩ T ⊆ A) {f' : E → E} (hf : EqOn f' f S) (hid : EqOn f' id T) :
    IsotopicToId S' (A ∪ T) f' := by
  obtain ⟨H, hH, h0, h1, hHA⟩ := h
  obtain ⟨K, hK, hKH, hKT⟩ := hH.exists_extend hS hT hST fun x hx t ht ↦
    hHA x ⟨hA hx, hx.1⟩ t ht
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨K, hK, fun x hx ↦ ?_, fun x hx ↦ ?_, fun a ha t ht ↦ ?_⟩
  · rcases hST.ge hx with h | h
    · rw [hKH (mk_mem_prod h h0'), h0 x h]
    · exact hKT x h 0 h0'
  · rcases hST.ge hx with h | h
    · rw [hKH (mk_mem_prod h h1'), h1 x h, hf h]
    · rw [hKT x h 1 h1', hid h, id]
  · by_cases h : a ∈ T
    · exact hKT a h t ht
    · have haS : a ∈ S := (hST.ge ha.2).resolve_right h
      rw [hKH (mk_mem_prod haS ht)]
      exact hHA a ⟨ha.1.resolve_right h, haS⟩ t ht

end IsotopicToId

end Canon.MarkedSphere
