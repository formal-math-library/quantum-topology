import Canon.Topology.Stratified.VariFramed
import Canon.AlgebraicTopology.FactorizationHomology.Operad

open CategoryTheory MonoidalCategory TopologicalSpace
open scoped NNReal

namespace VectInj

/-- An object of the Moore-path model of `ε`: the space `ℝⁿ` together with a frame, a linear
automorphism `g ∈ GLₙ(ℝ)`; `(n, id)` is the image of `n ∈ ℤ≥0`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
structure Framed : Type where
  /-- The dimension `n` of `ℝⁿ`. -/
  dim : ℕ
  /-- The frame `g ∈ GLₙ(ℝ)`. -/
  frame : EuclideanSpace ℝ (Fin dim) ≃L[ℝ] EuclideanSpace ℝ (Fin dim)

namespace Framed

/-- The space of linear injections `ℝᵐ ↪ ℝⁿ` (operator-norm topology), the hom-space of `Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
abbrev Inj (m n : ℕ) : Type :=
  {f : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) // Function.Injective f}

/-- The linear map `ℝᵐ → ℝⁿ` keeping the first coordinates and padding with zeros (truncating if
`n < m`); for `m ≤ n` it is the inclusion `NatPoset.inclusion`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def pad (m n : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun j => if hj : (j : ℕ) < m then x ⟨j, hj⟩ else 0
      map_add' x y := by
        ext j; by_cases hj : (j : ℕ) < m <;> simp only [hj, ↓reduceDIte, PiLp.add_apply, add_zero]
      map_smul' c x := by
        ext j; by_cases hj : (j : ℕ) < m <;>
          simp only [hj, ↓reduceDIte, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_zero] }

/-- `pad m n` keeps the first `m` coordinates and pads with zeros.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem pad_apply (m n : ℕ) (x : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    pad m n x j = if hj : (j : ℕ) < m then x ⟨j, hj⟩ else 0 := rfl

/-- For `m ≤ n`, `pad m n` is the standard inclusion used by `ε`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem pad_eq_inclusion {m n : ℕ} (h : m ≤ n) : pad m n = (NatPoset.inclusion h).1 := rfl

/-- `pad m m` is the identity.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem pad_self (m : ℕ) : pad m m = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun _ => PiLp.ext fun j => dif_pos j.2

/-- Padding twice is padding once, when the middle dimension is not smaller than the first.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem pad_comp_pad {l m : ℕ} (n : ℕ) (h : l ≤ m) : (pad m n).comp (pad l m) = pad l n := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun j => ?_
  change (if hj : (j : ℕ) < m then (if hj' : (j : ℕ) < l then v ⟨j, hj'⟩ else 0) else 0) =
    if hj : (j : ℕ) < l then v ⟨j, hj⟩ else 0
  split_ifs <;> first | rfl | omega

/-- A linear injection `ℝᵐ ↪ ℝⁿ` forces `m ≤ n`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem dim_le_of_injective {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hf : Function.Injective f) :
    m ≤ n := by
  simpa only [finrank_euclideanSpace_fin] using
    LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf

/-- The base point `h ∘ ι ∘ g⁻¹ : ℝᵐ → ℝⁿ` of the hom-space `(m, g) → (n, h)`: the paths of
that hom-space start here.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def base (a b : Framed) :
    EuclideanSpace ℝ (Fin a.dim) →L[ℝ] EuclideanSpace ℝ (Fin b.dim) :=
  (b.frame : _ →L[ℝ] _).comp ((pad a.dim b.dim).comp (a.frame.symm : _ →L[ℝ] _))

/-- The base point at `a → a` is the identity.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem base_self (a : Framed) : base a a = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [base, pad_self, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Base points compose, when the dimensions increase.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem base_comp_base {a b : Framed} (c : Framed) (h : a.dim ≤ b.dim) :
    (base b c).comp (base a b) = base a c := by
  refine ContinuousLinearMap.ext fun v => ?_
  have := congrArg (fun F => c.frame (F (a.frame.symm v))) (pad_comp_pad c.dim h)
  simpa only [base, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using this

/-- The hom-space `a → b` of the model: Moore paths of linear injections starting at `base a b`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
abbrev HomSpace (a b : Framed) : Type :=
  {γ : MoorePath (Inj a.dim b.dim) // (γ.1.2 0).1 = base a b}

/-- The end point of a morphism of the model, a linear injection; the structure map to `Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def endpoint {a b : Framed} (γ : HomSpace a b) : Inj a.dim b.dim := γ.1.1.2 γ.1.1.1

/-- Precomposition `f ↦ f ∘ g` with an injective linear map, a continuous map of spaces of
injections.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def precomp {l m n : ℕ} (g : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hg : Function.Injective g) : C(Inj m n, Inj l n) :=
  ⟨fun f => ⟨f.1.comp g, f.2.comp hg⟩,
    (isBoundedBilinearMap_comp.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩

/-- Postcomposition `g ↦ f ∘ g` with a linear injection, a continuous map.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def postcomp {l m n : ℕ} (f : Inj m n) : C(Inj l m, Inj l n) :=
  ⟨fun g => ⟨f.1.comp g.1, f.2.comp g.2⟩,
    (isBoundedBilinearMap_comp.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

/-- The start of a morphism `a → b` is injective, so `base a b` is. (A remark, not part of the
statement: hence `a.dim ≤ b.dim`, by `dim_le_of_injective`.)
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem base_injective {a b : Framed} (γ : HomSpace a b) : Function.Injective (base a b) := by
  rw [← γ.2]
  exact (γ.1.1.2 0).2

/-- A concatenation of Moore paths starts where its first path starts.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem trans_start {E : Type*} [TopologicalSpace E] (γ δ : MoorePath E)
    (h : γ.1.2 γ.1.1 = δ.1.2 0) : (γ.trans δ h).1.2 0 = γ.1.2 0 :=
  if_pos zero_le

/-- A concatenation of Moore paths ends where its second path ends.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem trans_end {E : Type*} [TopologicalSpace E] (γ δ : MoorePath E)
    (h : γ.1.2 γ.1.1 = δ.1.2 0) : (γ.trans δ h).1.2 (γ.trans δ h).1.1 = δ.1.2 δ.1.1 := by
  change (if γ.1.1 + δ.1.1 ≤ γ.1.1 then γ.1.2 (γ.1.1 + δ.1.1)
    else δ.1.2 (γ.1.1 + δ.1.1 - γ.1.1)) = _
  split_ifs with h₂
  · have h₀ : δ.1.1 = 0 := nonpos_iff_eq_zero.1 ((add_le_iff_nonpos_right _).1 h₂)
    rw [γ.2 _ le_self_add, h, h₀]
  · rw [add_tsub_cancel_left]

/-- Composition of the model: for `γ₁ : a → b` ending at `f₁` and `γ₂ : b → c` ending at `f₂`,
first `γ₂ ∘ base a b`, then `f₂ ∘ γ₁`; it starts at `base a c` and ends at `f₂ ∘ f₁`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def compFun {a b c : Framed} (p : HomSpace a b × HomSpace b c) : HomSpace a c :=
  ⟨(p.2.1.map (precomp (base a b) (base_injective p.1))).trans (p.1.1.map (postcomp (endpoint p.2)))
    (Subtype.ext (congrArg (fun g => (endpoint p.2).1.comp g) p.1.2.symm)), by
    rw [trans_start]
    change ((p.2.1.1.2 0).1.comp (base a b)) = base a c
    rw [p.2.2]
    exact base_comp_base c (dim_le_of_injective (base_injective p.1))⟩

/-- The identity of `a`: the constant path of length `0` at the identity (which is `base a a`).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def idPath (a : Framed) : HomSpace a a :=
  ⟨MoorePath.const ⟨ContinuousLinearMap.id ℝ _, Function.injective_id⟩, (base_self a).symm⟩

/-- The length of a composite is the sum of the lengths.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_length {a b c : Framed} (p : HomSpace a b × HomSpace b c) :
    (compFun p).1.1.1 = p.2.1.1.1 + p.1.1.1.1 := rfl

/-- The values of a composite path: first `γ₂ ∘ base a b`, then `f₂ ∘ γ₁`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_apply {a b c : Framed} (p : HomSpace a b × HomSpace b c) (t : ℝ≥0) :
    ((compFun p).1.1.2 t).1 = if t ≤ p.2.1.1.1 then (p.2.1.1.2 t).1.comp (base a b)
      else (endpoint p.2).1.comp (p.1.1.1.2 (t - p.2.1.1.1)).1 := by
  show (if t ≤ p.2.1.1.1 then precomp (base a b) (base_injective p.1) (p.2.1.1.2 t)
    else postcomp (endpoint p.2) (p.1.1.1.2 (t - p.2.1.1.1))).1 = _
  split_ifs <;> rfl

/-- A composite ends at the composite `f₂ ∘ f₁` of the end points.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_compFun {a b c : Framed} (p : HomSpace a b × HomSpace b c) :
    endpoint (compFun p) = postcomp (endpoint p.2) (endpoint p.1) :=
  trans_end _ _ (Subtype.ext (congrArg (fun g => (endpoint p.2).1.comp g) p.1.2.symm))

/-- The identity is a strict left unit.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_idPath_left {a b : Framed} (γ : HomSpace a b) : compFun (idPath a, γ) = γ := by
  refine Subtype.ext (Subtype.ext (Prod.ext (add_zero _) (ContinuousMap.ext fun t =>
    Subtype.ext ?_)))
  rw [compFun_apply]
  split_ifs with ht
  · rw [base_self]
    exact ContinuousLinearMap.comp_id _
  · change (endpoint γ).1.comp (ContinuousLinearMap.id ℝ _) = _
    rw [ContinuousLinearMap.comp_id, endpoint, ← γ.1.2 t (le_of_not_ge ht)]

/-- The identity is a strict right unit.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_idPath_right {a b : Framed} (γ : HomSpace a b) : compFun (γ, idPath b) = γ := by
  refine Subtype.ext (Subtype.ext (Prod.ext (zero_add _) (ContinuousMap.ext fun t =>
    Subtype.ext ?_)))
  rw [compFun_apply]
  split_ifs with ht
  · rw [nonpos_iff_eq_zero.1 ht]
    exact (ContinuousLinearMap.id_comp _).trans γ.2.symm
  · change (ContinuousLinearMap.id ℝ _).comp (γ.1.1.2 (t - 0)).1 = _
    rw [tsub_zero, ContinuousLinearMap.id_comp]

/-- Composition is strictly associative.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_assoc {a b c d : Framed} (x : HomSpace a b) (y : HomSpace b c)
    (z : HomSpace c d) : compFun (compFun (x, y), z) = compFun (x, compFun (y, z)) := by
  have hab := dim_le_of_injective (base_injective x)
  refine Subtype.ext (Subtype.ext (Prod.ext (add_assoc _ _ _).symm (ContinuousMap.ext fun t =>
    Subtype.ext ?_)))
  simp only [compFun_apply, compFun_length, endpoint_compFun, tsub_le_iff_left, tsub_tsub]
  split_ifs with h₁ h₂ h₃ <;>
    first
    | rfl
    | exact absurd (h₁.trans le_self_add) h₂
    | exact (congrArg (fun F => (z.1.1.2 t).1.comp F) (base_comp_base c hab)).symm.trans
        (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- Concatenation of Moore paths is continuous in families.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem continuous_trans {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    {A B : Z → MoorePath E} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ z, (A z).1.2 (A z).1.1 = (B z).1.2 0) :
    Continuous fun z => (A z).trans (B z) (h z) := by
  have hA₁ : Continuous fun z => (A z).1.1 := continuous_fst.comp (continuous_subtype_val.comp hA)
  have hA₂ : Continuous fun z => (A z).1.2 := continuous_snd.comp (continuous_subtype_val.comp hA)
  have hB₁ : Continuous fun z => (B z).1.1 := continuous_fst.comp (continuous_subtype_val.comp hB)
  have hB₂ : Continuous fun z => (B z).1.2 := continuous_snd.comp (continuous_subtype_val.comp hB)
  let G : C(Z × ℝ≥0, E) :=
    ⟨fun q => if q.2 ≤ (A q.1).1.1 then (A q.1).1.2 q.2 else (B q.1).1.2 (q.2 - (A q.1).1.1),
      Continuous.if_le ((hA₂.comp continuous_fst).eval continuous_snd)
        ((hB₂.comp continuous_fst).eval (continuous_snd.sub (hA₁.comp continuous_fst)))
        continuous_snd (hA₁.comp continuous_fst) fun q hq => by rw [hq, tsub_self, h]⟩
  exact ((hA₁.add hB₁).prodMk G.curry.continuous).subtype_mk _

/-- The image of a Moore path under a continuous map is continuous in families.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem continuous_map {E E' Z : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace Z] {A : Z → MoorePath E} {F : Z → C(E, E')} (hA : Continuous A)
    (hF : Continuous fun q : Z × E => F q.1 q.2) : Continuous fun z => (A z).map (F z) := by
  have hA₁ : Continuous fun z => (A z).1.1 := continuous_fst.comp (continuous_subtype_val.comp hA)
  have hA₂ : Continuous fun z => (A z).1.2 := continuous_snd.comp (continuous_subtype_val.comp hA)
  let G : C(Z × ℝ≥0, E') :=
    ⟨fun q => F q.1 ((A q.1).1.2 q.2),
      hF.comp (continuous_fst.prodMk ((hA₂.comp continuous_fst).eval continuous_snd))⟩
  exact (hA₁.prodMk G.curry.continuous).subtype_mk _

/-- Taking the end point is continuous.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem continuous_endpoint (a b : Framed) : Continuous (endpoint : HomSpace a b → _) := by
  have h₀ : Continuous fun γ : HomSpace a b => γ.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  exact continuous_eval.comp ((continuous_snd.comp h₀).prodMk (continuous_fst.comp h₀))

/-- Composition is continuous.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem continuous_compFun (a b c : Framed) :
    Continuous (compFun : HomSpace a b × HomSpace b c → HomSpace a c) := by
  refine Continuous.subtype_mk (f := fun p => (compFun p).1) ?_ (fun p => (compFun p).2)
  refine continuous_trans
    (A := fun p : HomSpace a b × HomSpace b c =>
      p.2.1.map (precomp (base a b) (base_injective p.1)))
    (B := fun p : HomSpace a b × HomSpace b c => p.1.1.map (postcomp (endpoint p.2)))
    (continuous_map (continuous_subtype_val.comp continuous_snd) ?_)
    (continuous_map (continuous_subtype_val.comp continuous_fst) ?_)
    (fun p => Subtype.ext (congrArg (fun g => (endpoint p.2).1.comp g) p.1.2.symm))
  · exact (isBoundedBilinearMap_comp.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)).subtype_mk _
  · exact (isBoundedBilinearMap_comp.continuous.comp
      ((continuous_subtype_val.comp ((continuous_endpoint b c).comp
        (continuous_snd.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The Moore-path model as a topological category: hom-spaces `HomSpace a b`, identities the
constant paths at the identity, composition `compFun`; strictly unital and associative.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable instance instEnrichedCategory : EnrichedCategory TopCat.{0} Framed where
  Hom a b := TopCat.of (HomSpace a b)
  id a := TopCat.ofHom ⟨fun _ => idPath a, continuous_const⟩
  comp a b c := TopCat.ofHom ⟨compFun, continuous_compFun a b c⟩
  id_comp _ _ := ConcreteCategory.hom_ext _ _ fun γ => compFun_idPath_left γ
  comp_id _ _ := ConcreteCategory.hom_ext _ _ fun γ => compFun_idPath_right γ
  assoc _ _ _ _ := ConcreteCategory.hom_ext _ _ fun x => compFun_assoc x.1 x.2.1 x.2.2

/-- The endpoint functor `Framed → Vectinj` (topological level): `(n, g) ↦ ℝⁿ`, a morphism to the
end of its path.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def endpointTop : EnrichedFunctor TopCat.{0} Framed VectInj where
  obj a := ⟨a.dim⟩
  map a b := TopCat.ofHom ⟨endpoint, continuous_endpoint a b⟩
  map_id _ := by ext; rfl
  map_comp _ _ _ := by ext p; exact endpoint_compFun (p.1, p.2)

/-- The Moore-path model as a simplicially enriched category (singular complexes of the
hom-spaces).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
abbrev Simplicial : Type := TransportEnrichment TopCat.toSSet.{0} Framed

/-- The Moore-path model of `ε` as a tangential structure: the category `Framed` over `Vectinj`
by the endpoint functor. Its fibrancy over `Vectinj` and the Dwyer–Kan equivalence
`ℤ≥0 → Framed` are not proved here.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def tangential : TangentialStructure where
  carrier := Simplicial
  toVectInj := EnrichedFunctor.transport TopCat.toSSet endpointTop

/-- The constant paths at the standard inclusions compose to the constant path at the composite
inclusion.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_const_inclusion {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) :
    compFun ((⟨MoorePath.const (NatPoset.inclusion h₁), ContinuousLinearMap.ext fun _ => rfl⟩ :
        HomSpace ⟨l, .refl ℝ _⟩ ⟨m, .refl ℝ _⟩),
      (⟨MoorePath.const (NatPoset.inclusion h₂), ContinuousLinearMap.ext fun _ => rfl⟩ :
        HomSpace ⟨m, .refl ℝ _⟩ ⟨n, .refl ℝ _⟩)) =
      ⟨MoorePath.const (NatPoset.inclusion (h₁.trans h₂)),
        ContinuousLinearMap.ext fun _ => rfl⟩ := by
  refine Subtype.ext (Subtype.ext (Prod.ext (add_zero 0) (ContinuousMap.ext fun t =>
    Subtype.ext ?_)))
  rw [compFun_apply]
  split_ifs <;>
    exact ContinuousLinearMap.ext fun v => congrArg (fun F => F v) (pad_comp_pad n h₁)

/-- The constant path at the inclusion `ℝᵐ ↪ ℝᵐ` is the identity of `(m, id)`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem const_inclusion_self (m : ℕ) :
    (⟨MoorePath.const (NatPoset.inclusion (le_refl m)), ContinuousLinearMap.ext fun _ => rfl⟩ :
      HomSpace ⟨m, .refl ℝ _⟩ ⟨m, .refl ℝ _⟩) = idPath _ :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => Subtype.ext (pad_self m))))

/-- The functor `ℤ≥0 → Framed` (topological level), `n ↦ (n, id)`, `m ≤ n ↦` the constant path
at the inclusion; followed by `endpointTop` it is `ε` on the nose.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def unitTop : EnrichedFunctor TopCat.{0} NatPoset Framed where
  obj n := ⟨n.val, ContinuousLinearEquiv.refl ℝ _⟩
  map _ _ := TopCat.ofHom ⟨fun h => ⟨MoorePath.const (NatPoset.inclusion h.2),
      ContinuousLinearMap.ext fun _ => rfl⟩, continuous_of_const fun _ _ => rfl⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun _ => const_inclusion_self n.val
  map_comp _ _ _ := ConcreteCategory.hom_ext _ _ fun x =>
    (compFun_const_inclusion x.1.2 x.2.2).symm

/-- An object of the Moore-path model of `[n] → ℤ≥0 → Vectinj` (the composite (2)): a framed
`ℝᵏ` with `k ≤ n`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
abbrev AtMost (n : ℕ) : Type := {a : Framed // a.dim ≤ n}

/-- The model of `[n]` as a topological category: the full subcategory of `Framed` on the
objects of dimension at most `n`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable instance instEnrichedCategoryAtMost (n : ℕ) :
    EnrichedCategory TopCat.{0} (AtMost n) where
  Hom a b := TopCat.of (HomSpace a.1 b.1)
  id a := TopCat.ofHom ⟨fun _ => idPath a.1, continuous_const⟩
  comp a b c := TopCat.ofHom ⟨compFun, continuous_compFun a.1 b.1 c.1⟩
  id_comp _ _ := ConcreteCategory.hom_ext _ _ fun γ => compFun_idPath_left γ
  comp_id _ _ := ConcreteCategory.hom_ext _ _ fun γ => compFun_idPath_right γ
  assoc _ _ _ _ := ConcreteCategory.hom_ext _ _ fun x => compFun_assoc x.1 x.2.1 x.2.2

/-- The endpoint functor of the model of `[n]` (topological level).
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def endpointAtMostTop (n : ℕ) : EnrichedFunctor TopCat.{0} (AtMost n) VectInj where
  obj a := ⟨a.1.dim⟩
  map a b := TopCat.ofHom ⟨endpoint, continuous_endpoint a.1 b.1⟩
  map_id _ := by ext; rfl
  map_comp _ _ _ := by ext p; exact endpoint_compFun (p.1, p.2)

/-- The Moore-path model of `[n] → Vectinj` as a tangential structure, for `n`-vari-framings.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def tangentialAtMost (n : ℕ) : TangentialStructure where
  carrier := TransportEnrichment TopCat.toSSet.{0} (AtMost n)
  toVectInj := EnrichedFunctor.transport TopCat.toSSet (endpointAtMostTop n)

end Framed

end VectInj
