import Canon.Topology.Homotopy.WellPointed
import Canon.AlgebraicTopology.HomologyTheory.EilenbergSteenrod
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.ProjIcc

universe u w

open CategoryTheory Topology unitInterval

namespace TopPair.Sanity

/-- `(I, {0})` as an NDR pair, `u = id`, `h(t, x) = (1 - t) x`. -/
noncomputable def intervalNDR : ContinuousMap.NDRPair ({0} : Set I) where
  u := ContinuousMap.id I
  h := ⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) * p.2, mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.2.1,
      mul_le_one₀ (by linarith [p.1.2.1]) p.2.2.1 p.2.2.2⟩,
    (by fun_prop : Continuous fun p : I × I ↦ (1 - (p.1 : ℝ)) * p.2).subtype_mk _⟩
  preimage_u_zero := rfl
  h_zero x := Subtype.ext (by
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, one_mul, Subtype.coe_eta])
  h_of_mem t a ha := by
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact Subtype.ext (by
      simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero, Set.Icc.mk_zero])
  h_one_mem x _ := Set.mem_singleton_iff.2 (Subtype.ext (by
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, Set.Icc.mk_zero,
      Set.Icc.coe_zero]))

/-- `(X, ∅)` as an NDR pair, `u ≡ 1`, `h(t, x) = x`. -/
def emptyNDR (X : Type*) [TopologicalSpace X] : ContinuousMap.NDRPair (∅ : Set X) where
  u := ContinuousMap.const X 1
  h := ContinuousMap.snd
  preimage_u_zero := Set.eq_empty_of_forall_notMem fun _ hx ↦ one_ne_zero (α := I) hx
  h_zero _ := rfl
  h_of_mem _ _ ha := absurd ha (Set.notMem_empty _)
  h_one_mem _ hx := absurd hx (lt_irrefl _)

/-- Points of a weak Hausdorff space are closed. -/
theorem isClosed_singleton_of_weakHausdorffSpace {Z : Type w} [TopologicalSpace Z]
    [h : WeakHausdorffSpace.{u} Z] (z : Z) : IsClosed ({z} : Set Z) := by
  have hc := h.isClosed_range (CompHaus.of PUnit.{u + 1}) (ContinuousMap.const _ z)
  convert hc using 1
  ext y
  exact ⟨fun hy ↦ ⟨PUnit.unit, (Set.mem_singleton_iff.1 hy).symm⟩,
    fun ⟨_, hy⟩ ↦ Set.mem_singleton_iff.2 hy.symm⟩

/-- The interval is weak Hausdorff. -/
theorem weakHausdorffSpace_I : WeakHausdorffSpace.{0} I :=
  ⟨fun _ g ↦ (isCompact_range g.continuous).isClosed⟩

/-- `(I, {0})` is an object of `K₂` (an endpoint of the interval).
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem isNDRPair_interval_zero : isNDRPair (ofSubset (X := TopCat.of I) ({0} : Set I)) := by
  refine ⟨(inferInstance : CompactlyGeneratedSpace I), weakHausdorffSpace_I, ⟨?_⟩⟩
  have h : Set.range (ofSubset (X := TopCat.of I) ({0} : Set I)).map = ({0} : Set I) :=
    Subtype.range_coe
  rw [h]
  exact intervalNDR

/-- `(I, ∅)` is an object of `K₂`: Davis–Kirk allow `A = ∅`.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem isNDRPair_interval_empty : isNDRPair (ofTopCat (TopCat.of I)) := by
  refine ⟨(inferInstance : CompactlyGeneratedSpace I), weakHausdorffSpace_I, ⟨?_⟩⟩
  have h : Set.range (ofTopCat (TopCat.of I)).map = (∅ : Set I) :=
    Set.eq_empty_of_forall_notMem fun _ ⟨a, _⟩ ↦ PEmpty.elim a
  rw [h]
  exact emptyNDR _

/-- `(ℕ ∪ {∞}, {∞})` is a closed pair of compact Hausdorff spaces that is not an NDR pair, hence not
an object of `K₂`: an NDR deformation would move an isolated point `n` near `∞` into `{∞}`, and
`{n}` is clopen.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem not_isNDRPair_onePoint_infty :
    ¬ isNDRPair (ofSubset (X := TopCat.of (OnePoint ℕ)) ({OnePoint.infty} : Set (OnePoint ℕ))) := by
  rintro ⟨-, -, ⟨R₀⟩⟩
  have hA : Set.range (ofSubset (X := TopCat.of (OnePoint ℕ))
      ({OnePoint.infty} : Set (OnePoint ℕ))).map = ({OnePoint.infty} : Set (OnePoint ℕ)) :=
    Subtype.range_coe
  have R : ContinuousMap.NDRPair ({OnePoint.infty} : Set (OnePoint ℕ)) := by
    rw [← hA]
    exact R₀
  have hu : R.u OnePoint.infty = 0 := (Set.ext_iff.1 R.preimage_u_zero OnePoint.infty).2 rfl
  have hmem : OnePoint.infty ∈ {x : OnePoint ℕ | R.u x < 1} := by
    change R.u OnePoint.infty < 1
    rw [hu]
    exact zero_lt_one
  obtain ⟨_, hn, n, rfl⟩ := mem_closure_iff.1
    ((OnePoint.denseRange_coe (X := ℕ)).closure_range ▸ Set.mem_univ OnePoint.infty)
    _ (isOpen_lt R.u.continuous continuous_const) hmem
  have hcl : IsClopen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
    ⟨isClosed_singleton, by
      rw [← Set.image_singleton]
      exact OnePoint.isOpen_image_coe.2 (isOpen_discrete _)⟩
  have hS : IsClopen {t : I | R.h (t, (n : OnePoint ℕ)) = n} :=
    hcl.preimage (f := fun t : I => R.h (t, (n : OnePoint ℕ))) (by fun_prop)
  rcases isClopen_iff.mp hS with h | h
  · have h0 : (0 : I) ∈ {t : I | R.h (t, (n : OnePoint ℕ)) = n} := R.h_zero _
    rw [h] at h0
    exact h0
  · have h1 : R.h (1, (n : OnePoint ℕ)) = n := (h ▸ Set.mem_univ (1 : I) :)
    exact OnePoint.coe_ne_infty n (h1.symm.trans (R.h_one_mem _ hn))

/-- `(Sierpiński space, ∅)` does not satisfy `isNDRPair` (not weak Hausdorff). -/
theorem not_isNDRPair_sierpinski : ¬ isNDRPair (ofTopCat (TopCat.of Prop)) := by
  rintro ⟨-, hwh, -⟩
  have hc : IsClosed ({True} : Set Prop) :=
    isClosed_singleton_of_weakHausdorffSpace (Z := Prop) (h := hwh) True
  have hs : True ⤳ False := by
    change 𝓝 True ≤ 𝓝 False
    rw [nhds_false]
    exact le_top
  exact of_eq_true (Set.mem_singleton_iff.mp (hs.mem_closed hc (Set.mem_singleton _)))

/-- No object of `K₂` is `(Sierpiński space, ∅)`: the space is not weak Hausdorff (its point `True`
is not closed), although `(X, ∅)` is an NDR pair.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem NDRPairCat.obj_ne_sierpinski (P : NDRPairCat.{0}) : P.obj ≠ ofTopCat (TopCat.of Prop) :=
  fun h ↦ not_isNDRPair_sierpinski (h ▸ P.property)

end TopPair.Sanity

namespace PointedCGWHTop.Sanity

/-- `(I, 0)` as an object of `T*`. -/
def intervalZero : PointedCGWHTop.{0, 0} :=
  Under.mk (ObjectProperty.homMk
    (Y := ⟨CompactlyGenerated.of I, TopPair.Sanity.weakHausdorffSpace_I⟩)
    (ConcreteCategory.ofHom (ContinuousMap.const _ (0 : I))))

/-- The one-point space based at its point, as an object of `T*`. -/
def point : PointedCGWHTop.{0, 0} :=
  Under.mk (ObjectProperty.homMk
    (Y := ⟨CompactlyGenerated.of PUnit, ⟨fun _ g ↦ (isCompact_range g.continuous).isClosed⟩⟩)
    (ConcreteCategory.ofHom (ContinuousMap.const _ PUnit.unit)))

/-- The one-point compactification `ℕ ∪ {∞}` based at `∞`, as an object of `T*`. -/
def onePointInfty : PointedCGWHTop.{0, 0} :=
  Under.mk (ObjectProperty.homMk
    (Y := ⟨CompactlyGenerated.of (OnePoint ℕ), ⟨fun _ g ↦ (isCompact_range g.continuous).isClosed⟩⟩)
    (ConcreteCategory.ofHom (ContinuousMap.const _ (OnePoint.infty : OnePoint ℕ))))

/-- `0` is a nondegenerate basepoint of `I` (Hatcher's explicit HEP for `{0} ⊆ I`). -/
theorem isWellPointed_zero : IsWellPointed (0 : I) := by
  intro Y _ φ H hH
  have c1 : Continuous fun p : I × I => φ (Set.projIcc 0 1 zero_le_one ((p.1 : ℝ) - p.2)) :=
    φ.continuous.comp (continuous_projIcc.comp (by fun_prop))
  have c2 : Continuous fun p : I × I =>
      H (PUnit.unit, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) - p.1)) :=
    H.continuous.comp (continuous_const.prodMk (continuous_projIcc.comp (by fun_prop)))
  refine ⟨⟨fun p => if (p.2 : ℝ) ≤ p.1 then φ (Set.projIcc 0 1 zero_le_one ((p.1 : ℝ) - p.2))
      else H (PUnit.unit, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) - p.1)),
    c1.if_le c2 (by fun_prop) (by fun_prop) fun p (hp : (p.2 : ℝ) = p.1) => ?_⟩,
    fun x => ?_, fun a t => ?_⟩
  · rw [hp, sub_self, Set.projIcc_left]
    exact (hH PUnit.unit).symm
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, Set.projIcc_val,
      unitInterval.nonneg x, if_true]
  · dsimp only [ContinuousMap.coe_mk, ContinuousMap.const_apply]
    split_ifs with ht
    · obtain rfl : t = 0 := le_antisymm ht unitInterval.nonneg'
      rw [sub_self, Set.projIcc_left]
      exact (hH a).symm
    · rw [Set.Icc.coe_zero, sub_zero, Set.projIcc_val]

/-- `∞ ∈ ℕ ∪ {∞}` is a degenerate basepoint. In the HEP for the mapping cylinder
`X × 0 ∪ {∞} × I`, each isolated point `n` stays in `{n} × 0`, so by continuity at `∞` the
extension would send `(∞, 1)` to height `0`, not to `(∞, 1)`. -/
theorem not_isWellPointed_infty : ¬ IsWellPointed (OnePoint.infty : OnePoint ℕ) := by
  intro hw
  obtain ⟨H', h0, h1⟩ := hw {p : OnePoint ℕ × I // p.2 = 0 ∨ p.1 = OnePoint.infty}
    ⟨fun x => ⟨(x, 0), Or.inl rfl⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
    ⟨fun p => ⟨(OnePoint.infty, p.2), Or.inr rfl⟩,
      (continuous_const.prodMk continuous_snd).subtype_mk _⟩
    (fun _ => rfl)
  have key : ∀ n : ℕ, (H' ((n : OnePoint ℕ), 1)).1.2 = 0 := by
    intro n
    have hn : IsClopen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
      ⟨isClosed_singleton, by
        rw [← Set.image_singleton]
        exact OnePoint.isOpen_image_coe.2 (isOpen_discrete _)⟩
    have hS : IsClopen {t : I | (H' ((n : OnePoint ℕ), t)).1.1 = n} :=
      hn.preimage (f := fun t : I => (H' ((n : OnePoint ℕ), t)).1.1) (by fun_prop)
    rcases isClopen_iff.mp hS with h | h
    · have hmem : (0 : I) ∈ {t : I | (H' ((n : OnePoint ℕ), t)).1.1 = n} := by
        change (H' ((n : OnePoint ℕ), 0)).1.1 = n
        rw [h0]
        rfl
      rw [h] at hmem
      exact absurd hmem (Set.notMem_empty _)
    · have hmem : (1 : I) ∈ {t : I | (H' ((n : OnePoint ℕ), t)).1.1 = n} := h ▸ Set.mem_univ _
      rcases (H' ((n : OnePoint ℕ), 1)).2 with h2 | h2
      · exact h2
      · exact absurd (hmem.symm.trans h2) (OnePoint.coe_ne_infty n)
  have hC : IsClosed {x : OnePoint ℕ | (H' (x, 1)).1.2 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hinf : (OnePoint.infty : OnePoint ℕ) ∈ {x : OnePoint ℕ | (H' (x, 1)).1.2 = 0} := by
    have hsub : closure (Set.range (OnePoint.some : ℕ → OnePoint ℕ)) ⊆
        {x | (H' (x, 1)).1.2 = 0} :=
      hC.closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; exact key n)
    exact hsub ((OnePoint.denseRange_coe (X := ℕ)).closure_range ▸ Set.mem_univ _)
  have hinf' : (H' (OnePoint.infty, 1)).1.2 = 0 := hinf
  have h1' : (H' (OnePoint.infty, 1)).1.2 = 1 := congrArg (fun m => m.1.2) (h1 PUnit.unit 1)
  exact one_ne_zero (h1'.symm.trans hinf')

/-- `(I, 0)` is an object of `K*`.
Catalogue: ht-def-category-of-well-pointed-compactly-generated-spaces. -/
theorem isWellPointed_intervalZero : isWellPointed intervalZero :=
  isWellPointed_zero

/-- Degenerate case: the one-point space, based at its point, is an object of `K*` (a based space
is never empty). The homotopy extension is `(x, t) ↦ H(∗, t)`.
Catalogue: ht-def-category-of-well-pointed-compactly-generated-spaces. -/
theorem isWellPointed_point : isWellPointed point := by
  intro Y _ φ H hH
  exact ⟨⟨fun p ↦ H (PUnit.unit, p.2), by fun_prop⟩, fun x ↦ hH x, fun _ _ ↦ rfl⟩

/-- `(ℕ ∪ {∞}, ∞)` does not satisfy `isWellPointed`. -/
theorem not_isWellPointed_onePointInfty : ¬ isWellPointed onePointInfty :=
  not_isWellPointed_infty

/-- No object of `K*` is `(ℕ ∪ {∞}, ∞)`, a compact Hausdorff based space whose basepoint is closed
but degenerate.
Catalogue: ht-def-category-of-well-pointed-compactly-generated-spaces. -/
theorem obj_ne_onePointInfty (X : WellPointedCGWHTop.{0, 0}) : X.obj ≠ onePointInfty := fun h ↦ by
  have hX := h ▸ X.property
  exact not_isWellPointed_onePointInfty hX

/-- The basepoint of every object of `K*` is closed, so `{x₀} ⊆ X` is a cofibration of a closed
pair in Davis–Kirk's sense.
Catalogue: ht-def-category-of-well-pointed-compactly-generated-spaces. -/
theorem isClosed_basepoint (X : WellPointedCGWHTop.{u, w}) :
    IsClosed ({X.obj.hom.hom PUnit.unit} : Set X.obj.right.obj.toTop) :=
  TopPair.Sanity.isClosed_singleton_of_weakHausdorffSpace (Z := X.obj.right.obj.toTop)
    (h := X.obj.right.property) _

end PointedCGWHTop.Sanity

namespace PointedTopCat.Sanity

variable {J : Type u} (X : J → PointedTopCat.{u})

/-- Every point of the wedge is a class. -/
theorem exists_mk (w : (iWedge X).right) :
    ∃ a, (Quot.mk _ a : (iWedge X).right) = w :=
  Quot.exists_rep w

/-- The class of a summand's basepoint is the basepoint of the wedge. -/
theorem mk_inr_pt (k : J) :
    (Quot.mk _ (.inr ⟨k, (X k).pt⟩) : (iWedge X).right) = (iWedge X).pt :=
  (Quot.sound ⟨rfl, k, rfl⟩).symm

/-- The summand-`j` component of a point of `∗ ⊔ ∐ₖ Xₖ` (the basepoint off `Xⱼ`). -/
noncomputable def proj [DecidableEq J] (j : J) :
    PUnit.{u + 1} ⊕ (Σ k, (X k).right) → (X j).right :=
  Sum.elim (fun _ ↦ (X j).pt) fun p ↦ if h : p.1 = j then h ▸ p.2 else (X j).pt

/-- `proj` on the summand `j`. -/
theorem proj_inr_self [DecidableEq J] (j : J) (x : (X j).right) :
    proj X j (.inr ⟨j, x⟩) = x := by
  simp only [proj, Sum.elim_inr, ↓reduceDIte]

/-- `proj` off the summand `j`. -/
theorem proj_inr_of_ne [DecidableEq J] {j k : J} (h : k ≠ j) (x : (X k).right) :
    proj X j (.inr ⟨k, x⟩) = (X j).pt := by
  simp only [proj, Sum.elim_inr, h, ↓reduceDIte]

/-- The retraction `⋁ₖ Xₖ → Xⱼ` collapsing every other summand to the basepoint. -/
noncomputable def retraction [DecidableEq J] (j : J) : C((iWedge X).right, (X j).right) :=
  ⟨Quot.lift (proj X j) (by
      rintro _ _ ⟨rfl, k, rfl⟩
      by_cases h : k = j
      · subst h
        rw [proj_inr_self]
        rfl
      · rw [proj_inr_of_ne X h]
        rfl),
    continuous_quot_lift _ (show Continuous (proj X j) from
      continuous_const.sumElim (continuous_sigma fun k ↦ by
        by_cases h : k = j
        · subst h
          simpa only [↓reduceDIte] using continuous_id'
        · simpa only [h, ↓reduceDIte] using continuous_const))⟩

/-- `retraction` on a class. -/
theorem retraction_mk [DecidableEq J] (j : J) (a : PUnit.{u + 1} ⊕ (Σ k, (X k).right)) :
    retraction X j (Quot.mk _ a) = proj X j a :=
  rfl

/-- The retraction is a left inverse of `ιⱼ`. -/
theorem retraction_ι [DecidableEq J] (j : J) (x : (X j).right) :
    retraction X j ((iWedge.ι X j).right.hom x) = x := by
  rw [iWedge.ι_apply, retraction_mk, proj_inr_self]

/-- The wedge of the empty family is a point.
Catalogue: ht-def-wedge-sum. -/
theorem subsingleton_iWedge_of_isEmpty [IsEmpty J] : Subsingleton (iWedge X).right := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := exists_mk X a
  obtain ⟨b, rfl⟩ := exists_mk X b
  rcases a with ⟨⟩ | ⟨j, _⟩
  · rcases b with ⟨⟩ | ⟨j, _⟩
    · rfl
    · exact (IsEmpty.false j).elim
  · exact (IsEmpty.false j).elim

/-- Each inclusion `ιⱼ : Xⱼ → ⋁ₖ Xₖ` is injective: only basepoints are identified. The proof
checks here, not in a helper, that the summand-`j` component `proj` respects the wedge's relation,
so a relation identifying more than the basepoints makes this proposition fail.
Catalogue: ht-def-wedge-sum. -/
theorem injective_ι (j : J) : Function.Injective (iWedge.ι X j).right.hom := by
  classical
  intro x y h
  have hr := congrArg (Quot.lift (proj X j) (by
    rintro _ _ ⟨rfl, k, rfl⟩
    by_cases hk : k = j
    · subst hk
      rw [proj_inr_self]
      rfl
    · rw [proj_inr_of_ne X hk]
      rfl)) h
  exact (proj_inr_self X j x).symm.trans (hr.trans (proj_inr_self X j y))

/-- Every point of the wedge is the basepoint or lies in the image of some `ιⱼ`: the wedge is the
union of its summands (not, e.g., their product).
Catalogue: ht-def-wedge-sum. -/
theorem eq_pt_or_exists_ι (w : (iWedge X).right) :
    w = (iWedge X).pt ∨ ∃ j x, (iWedge.ι X j).right.hom x = w := by
  obtain ⟨a, rfl⟩ := exists_mk X w
  rcases a with ⟨⟩ | ⟨j, x⟩
  · exact .inl rfl
  · exact .inr ⟨j, x, rfl⟩

/-- If every summand other than `Xⱼ` is a point, `ιⱼ : Xⱼ → ⋁ₖ Xₖ` is a homeomorphism; in
particular `X ∨ ∗ ≅ X`.
Catalogue: ht-def-wedge-sum. -/
theorem exists_homeomorph_ι [DecidableEq J] (j : J)
    (hX : ∀ k, k ≠ j → Subsingleton (X k).right) :
    ∃ e : (X j).right ≃ₜ (iWedge X).right, ∀ x, e x = (iWedge.ι X j).right.hom x := by
  refine ⟨⟨⟨(iWedge.ι X j).right.hom, retraction X j, retraction_ι X j, fun w ↦ ?_⟩,
    (iWedge.ι X j).right.hom.continuous, (retraction X j).continuous⟩, fun _ ↦ rfl⟩
  obtain ⟨a, rfl⟩ := exists_mk X w
  rcases a with ⟨⟩ | ⟨k, x⟩
  · exact mk_inr_pt X j
  · by_cases h : k = j
    · subst h
      rw [retraction_mk, proj_inr_self]
      rfl
    · obtain rfl : x = (X k).pt := @Subsingleton.elim _ (hX k h) x (X k).pt
      rw [retraction_mk, proj_inr_of_ne X h]
      exact (mk_inr_pt X j).trans (mk_inr_pt X k).symm

/-- `iWedge` is, definitionally, the wedge `PointedTopCat.wedge` of
`Canon.AlgebraicTopology.HomologyTheory.EilenbergSteenrod` (the same quotient, same basepoint).
Catalogue: ht-def-wedge-sum. -/
theorem iWedge_eq_wedge : iWedge X = wedge X :=
  rfl

/-- The inclusions `iWedge.ι` are, definitionally, the inclusions `PointedTopCat.wedge.ι` of
`Canon.AlgebraicTopology.HomologyTheory.EilenbergSteenrod`.
Catalogue: ht-def-wedge-sum. -/
theorem iWedge.ι_eq_wedge_ι (j : J) : iWedge.ι X j = wedge.ι X j :=
  rfl

end PointedTopCat.Sanity
