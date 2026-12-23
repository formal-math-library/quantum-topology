import Canon.Topology.Stratified.VariFraming
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Mathlib.Topology.Homotopy.Contractible

open CategoryTheory TopologicalSpace

namespace VectInj.Framed

/-- The base point `h ∘ ι ∘ g⁻¹` of the hom-space `(m, g) → (n, h)` is injective when `m ≤ n`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem base_injective_of_le {a b : Framed} (h : a.dim ≤ b.dim) :
    Function.Injective (base a b) := by
  have hι : Function.Injective (pad a.dim b.dim) := by
    rw [pad_eq_inclusion h]
    exact (NatPoset.inclusion h).2
  intro x y hxy
  exact a.frame.symm.injective (hι (b.frame.injective hxy))

/-- The straight morphism `a → b` of the model (for `a.dim ≤ b.dim`): the constant path of length
`0` at the base point `h ∘ ι ∘ g⁻¹`. It lies over the base point in `Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def straight (a b : Framed) (h : a.dim ≤ b.dim) : HomSpace a b :=
  ⟨MoorePath.const ⟨base a b, base_injective_of_le h⟩, rfl⟩

/-- The straight morphism ends at the base point.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_straight (a b : Framed) (h : a.dim ≤ b.dim) :
    (endpoint (straight a b h)).1 = base a b := rfl

/-- The straight morphism has length `0`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem straight_length (a b : Framed) (h : a.dim ≤ b.dim) : (straight a b h).1.1.1 = 0 := rfl

/-- The straight morphism `a → a` is the identity of `a`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem straight_self (a : Framed) (h : a.dim ≤ a.dim) : straight a a h = idPath a :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => Subtype.ext (base_self a))))

/-- Straight morphisms compose strictly: `straight b c ∘ straight a b = straight a c`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_straight {a b c : Framed} (h₁ : a.dim ≤ b.dim) (h₂ : b.dim ≤ c.dim) :
    compFun (straight a b h₁, straight b c h₂) = straight a c (h₁.trans h₂) := by
  refine Subtype.ext (Subtype.ext (Prod.ext (add_zero 0) (ContinuousMap.ext fun t =>
    Subtype.ext ?_)))
  rw [compFun_apply]
  split_ifs <;> exact base_comp_base c h₁

/-- Between objects of the same dimension, the straight morphisms `a → b` and `b → a` are mutually
inverse: `straight b a ∘ straight a b` is the identity of `a`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_straight_straight {a b : Framed} (h : a.dim = b.dim) :
    compFun (straight a b h.le, straight b a h.ge) = idPath a :=
  (compFun_straight h.le h.ge).trans (straight_self a _)

/-- Every object `(n, g)` of the model is isomorphic to the image `(n, id)` of `n ∈ ℤ≥0`, by the
straight morphisms both ways (the first composite).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_straight_unitTop (a : Framed) :
    compFun (straight (unitTop.obj ⟨a.dim⟩) a le_rfl, straight a (unitTop.obj ⟨a.dim⟩) le_rfl) =
      idPath (unitTop.obj ⟨a.dim⟩) :=
  compFun_straight_straight (a := unitTop.obj ⟨a.dim⟩) (b := a) rfl

/-- Every object `(n, g)` of the model is isomorphic to the image `(n, id)` of `n ∈ ℤ≥0` (the
second composite).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_straight_unitTop' (a : Framed) :
    compFun (straight a (unitTop.obj ⟨a.dim⟩) le_rfl, straight (unitTop.obj ⟨a.dim⟩) a le_rfl) =
      idPath a :=
  compFun_straight_straight (a := a) (b := unitTop.obj ⟨a.dim⟩) rfl

/-- The frame change of `a = (n, g)` by an automorphism `e` of `ℝⁿ`: the object `(n, e ∘ g)`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def reframe (a : Framed)
    (e : EuclideanSpace ℝ (Fin a.dim) ≃L[ℝ] EuclideanSpace ℝ (Fin a.dim)) : Framed :=
  ⟨a.dim, a.frame.trans e⟩

/-- The base point of `a → reframe a e` is `e`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem base_reframe (a : Framed)
    (e : EuclideanSpace ℝ (Fin a.dim) ≃L[ℝ] EuclideanSpace ℝ (Fin a.dim)) :
    base a (reframe a e) =
      (e : EuclideanSpace ℝ (Fin a.dim) →L[ℝ] EuclideanSpace ℝ (Fin a.dim)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change (a.frame.trans e) (pad a.dim a.dim (a.frame.symm v)) = e v
  rw [pad_self, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Isomorphisms lift along the endpoint functor: the straight morphism `a → reframe a e` ends at
the given automorphism `e` of `ℝⁿ`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_straight_reframe (a : Framed)
    (e : EuclideanSpace ℝ (Fin a.dim) ≃L[ℝ] EuclideanSpace ℝ (Fin a.dim)) :
    (endpoint (straight a (reframe a e) le_rfl)).1 =
      (e : EuclideanSpace ℝ (Fin a.dim) →L[ℝ] EuclideanSpace ℝ (Fin a.dim)) :=
  base_reframe a e

/-- The lift of `e` is an isomorphism of the model: its composite with the straight morphism back is
the identity of `a`, and the other composite the identity of `reframe a e`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem isIso_straight_reframe (a : Framed)
    (e : EuclideanSpace ℝ (Fin a.dim) ≃L[ℝ] EuclideanSpace ℝ (Fin a.dim)) :
    compFun (straight a (reframe a e) le_rfl, straight (reframe a e) a le_rfl) = idPath a ∧
      compFun (straight (reframe a e) a le_rfl, straight a (reframe a e) le_rfl) =
        idPath (reframe a e) :=
  ⟨compFun_straight_straight (a := a) (b := reframe a e) rfl,
    compFun_straight_straight (a := reframe a e) (b := a) rfl⟩

section Contraction

open scoped NNReal unitInterval

/-- The length `s · L` at which a Moore path of length `L` is cut at time `s ∈ [0, 1]`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def truncLength (s : I) (L : ℝ≥0) : ℝ≥0 := ⟨s.1 * L, mul_nonneg s.2.1 L.2⟩

/-- The cut length is continuous in `s` and `L`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem continuous_truncLength :
    Continuous fun q : I × ℝ≥0 => truncLength q.1 q.2 :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- Cutting at time `0` gives length `0`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem truncLength_zero (L : ℝ≥0) : truncLength 0 L = 0 := Subtype.ext (zero_mul _)

/-- Cutting at time `1` keeps the length.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem truncLength_one (L : ℝ≥0) : truncLength 1 L = L := Subtype.ext (one_mul _)

/-- The Moore path `γ` of length `L` cut at time `s`: the path `t ↦ γ(min t (s L))` of length
`s L`; it still starts at the base point, so it is again a morphism `a → b`; its end point is
`γ(s L)`, in general not that of `γ`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def truncate {a b : Framed} (s : I) (γ : HomSpace a b) : HomSpace a b :=
  ⟨⟨(truncLength s γ.1.1.1,
      ⟨fun t => γ.1.1.2 (min t (truncLength s γ.1.1.1)),
        γ.1.1.2.continuous.comp (continuous_id.min continuous_const)⟩),
    fun t ht => by
      change γ.1.1.2 (min t _) = γ.1.1.2 (min _ _)
      rw [min_eq_right ht, min_self]⟩, by
    change (γ.1.1.2 (min 0 _)).1 = _
    rw [min_eq_left zero_le]
    exact γ.2⟩

/-- Cut at time `0`, every morphism `a → b` becomes the straight morphism.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem truncate_zero {a b : Framed} (h : a.dim ≤ b.dim) (γ : HomSpace a b) :
    truncate 0 γ = straight a b h := by
  refine Subtype.ext (Subtype.ext (Prod.ext (truncLength_zero _) (ContinuousMap.ext fun t =>
    Subtype.ext ?_)))
  change (γ.1.1.2 (min t (truncLength 0 γ.1.1.1))).1 = base a b
  rw [truncLength_zero, min_eq_right zero_le]
  exact γ.2

/-- Cut at time `1`, a morphism is unchanged.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem truncate_one {a b : Framed} (γ : HomSpace a b) : truncate 1 γ = γ := by
  refine Subtype.ext (Subtype.ext (Prod.ext (truncLength_one _) (ContinuousMap.ext fun t => ?_)))
  change γ.1.1.2 (min t (truncLength 1 γ.1.1.1)) = γ.1.1.2 t
  rw [truncLength_one]
  rcases le_total t γ.1.1.1 with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, γ.1.2 t ht]

/-- Cutting is continuous in the time and the path.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem continuous_truncate (a b : Framed) :
    Continuous fun q : I × HomSpace a b => truncate q.1 q.2 := by
  have h₀ : Continuous fun γ : HomSpace a b => γ.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hL : Continuous fun q : I × HomSpace a b => q.2.1.1.1 :=
    continuous_fst.comp (h₀.comp continuous_snd)
  have hF : Continuous fun q : I × HomSpace a b => q.2.1.1.2 :=
    continuous_snd.comp (h₀.comp continuous_snd)
  have hℓ : Continuous fun q : I × HomSpace a b => truncLength q.1 q.2.1.1.1 :=
    continuous_truncLength.comp (continuous_fst.prodMk hL)
  let G : C((I × HomSpace a b) × ℝ≥0, Inj a.dim b.dim) :=
    ⟨fun q => q.1.2.1.1.2 (min q.2 (truncLength q.1.1 q.1.2.1.1.1)),
      continuous_eval.comp ((hF.comp continuous_fst).prodMk
        (continuous_snd.min (hℓ.comp continuous_fst)))⟩
  exact ((hℓ.prodMk G.curry.continuous).subtype_mk _).subtype_mk _

/-- The contraction of the hom-space `a → b` (for `a.dim ≤ b.dim`) onto the straight morphism, by
cutting paths: a homotopy from the constant map at `straight a b` to the identity.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def contraction {a b : Framed} (h : a.dim ≤ b.dim) :
    ContinuousMap.Homotopy (ContinuousMap.const (HomSpace a b) (straight a b h))
      (ContinuousMap.id (HomSpace a b)) where
  toFun q := truncate q.1 q.2
  continuous_toFun := continuous_truncate a b
  map_zero_left γ := truncate_zero h γ
  map_one_left γ := truncate_one γ

/-- Every hom-space `a → b` of the model with `a.dim ≤ b.dim` is contractible (for `a.dim > b.dim`
it is empty).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem contractibleSpace_homSpace {a b : Framed} (h : a.dim ≤ b.dim) :
    ContractibleSpace (HomSpace a b) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨straight a b h, ⟨(contraction h).symm⟩⟩

end Contraction

section HomotopyCategory

open MonoidalCategory SimplicialCategory Opposite Simplicial

/-- The vertex of the singular complex of a space at a point `x` (the constant `0`-simplex).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def vertex {T : TopCat.{0}} (x : T) : (TopCat.toSSet.obj T) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv T (op ⦋0⦌)).symm (ContinuousMap.const _ x)

/-- A simplex of `Sing X × Sing Y` is the pair of its two simplices.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem toSSetObjEquiv_μ {X Y : TopCat.{0}} (n : SimplexCategoryᵒᵖ)
    (a : (TopCat.toSSet.obj X).obj n) (b : (TopCat.toSSet.obj Y).obj n) (z) :
    TopCat.toSSetObjEquiv _ n ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app n (a, b)) z =
      (TopCat.toSSetObjEquiv _ n a z, TopCat.toSSetObjEquiv _ n b z) := by
  have h1 := congrArg (fun f => TopCat.toSSetObjEquiv _ n (f.app n (a, b)) z)
    (Functor.Monoidal.μ_fst TopCat.toSSet X Y)
  have h2 := congrArg (fun f => TopCat.toSSetObjEquiv _ n (f.app n (a, b)) z)
    (Functor.Monoidal.μ_snd TopCat.toSSet X Y)
  exact Prod.ext h1 h2

/-- The singular complex of a map acts on simplices by composition.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem toSSetObjEquiv_map {X Y : TopCat.{0}} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (a : (TopCat.toSSet.obj X).obj n) (z) :
    TopCat.toSSetObjEquiv _ n ((TopCat.toSSet.map f).app n a) z =
      f (TopCat.toSSetObjEquiv _ n a z) := rfl

/-- An object of the model, seen in the homotopy category `π₀` of the simplicial model.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
abbrev toHo (a : Framed) : HomotopyCategory Simplicial := a

/-- The class in `π₀` of the mapping space of a morphism (a point of the hom-space) of the model.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def cls {a b : Framed} (γ : HomSpace a b) : toHo a ⟶ toHo b :=
  SSet.π₀.mk (X := TopCat.toSSet.obj (TopCat.of (HomSpace a b)))
    (vertex (T := TopCat.of (HomSpace a b)) γ)

/-- Composition in `π₀` of the classes of morphisms is the class of the composite.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem cls_comp {a b c : Framed} (γ : HomSpace a b) (δ : HomSpace b c) :
    cls γ ≫ cls δ = cls (compFun (γ, δ)) := by
  change SSet.π₀.mk _ = SSet.π₀.mk _
  congr 1
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext z
  erw [TransportEnrichment.eComp_eq TopCat.toSSet (C := Framed) a b c]
  erw [SSet.comp_app]
  erw [toSSetObjEquiv_map, toSSetObjEquiv_μ]
  simp only [vertex]
  rfl

/-- The identity in `π₀` is the class of the identity path.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem cls_id (a : Framed) : 𝟙 (toHo a) = cls (idPath a) := by
  change SSet.π₀.mk _ = SSet.π₀.mk _
  congr 1

/-- In `π₀` of the simplicial model, every object `(n, g)` is isomorphic to the image `(n, id)` of
`n ∈ ℤ≥0`, by the classes of the straight morphisms.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def isoUnit (a : Framed) : toHo (unitTop.obj ⟨a.dim⟩) ≅ toHo a where
  hom := cls (straight (unitTop.obj ⟨a.dim⟩) a le_rfl)
  inv := cls (straight a (unitTop.obj ⟨a.dim⟩) le_rfl)
  hom_inv_id := by rw [cls_comp, compFun_straight_unitTop, cls_id]
  inv_hom_id := by rw [cls_comp, compFun_straight_unitTop', cls_id]

/-- The functor `ℤ≥0 → Framed` of the simplicial model is essentially surjective on homotopy
categories: the first clause of `EnrichedFunctor.IsDwyerKanEquivalence` for it. (The second
clause, weak equivalences of mapping spaces, is not proved here.)
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem essSurj_homotopyCategoryMap_unit :
    (EnrichedFunctor.transport TopCat.toSSet unitTop).homotopyCategoryMap.EssSurj :=
  ⟨fun a => ⟨⟨a.dim⟩, ⟨isoUnit a⟩⟩⟩

end HomotopyCategory

end VectInj.Framed
