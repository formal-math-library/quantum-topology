/-
Equivariant bundles of representations and the quotient of the tautological bundle of projective
space.
-/
import Canon.Lemmas.Topology.VectorBundle.TrivializationOfEquiv
import Canon.Topology.VectorBundle.Constructions
import Canon.Topology.VectorBundle.GVectorBundle
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Equivariant vector bundles over points and projective spaces

A continuous representation of a topological group gives a product bundle over every space with
an action.  The unitary group `U(m + 1)` acts on the projective space of `ℂ^(m + 1)` and linearly
on the quotient of `ℂ^(m + 1)` by each line, and these quotients form an equivariant vector
bundle of rank `m`.

## Main definitions

* `Topology.GVectorBundle.ofRepresentation`: the product bundle of a representation.
* `Topology.GVectorBundle.tautologicalQuotient`: the quotient bundle on projective space.
-/

open Bundle Set
open scoped LinearAlgebra.Projectivization

namespace Topology.GVectorBundle

universe u v

section Representation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The bijection from the total space of a constant family onto the product. -/
def totalSpaceProd (X : Type v) (F : Type) : TotalSpace ℂ (fun _ : X => F) ≃ X × F where
  toFun z := (z.proj, z.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (X : Type v) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {n : ℕ}

/-- The product bundle `X × ℂ^n` of a continuous representation `ρ` of `G` on `ℂ^n`, with
`g (x, v) = (g x, ρ g v)`. -/
noncomputable def ofRepresentation (ρ : Representation ℂ G (Fin n → ℂ))
    (hρ : Continuous fun p : G × (Fin n → ℂ) => ρ p.1 p.2) : GVectorBundle.{u, v, 0} G X :=
  letI : TopologicalSpace (TotalSpace ℂ fun _ : X => Fin n → ℂ) :=
    TopologicalSpace.induced (totalSpaceProd X (Fin n → ℂ)) inferInstance
  have hz : Continuous (totalSpaceProd X (Fin n → ℂ)) := continuous_induced_dom
  letI : MulAction G (TotalSpace ℂ fun _ : X => Fin n → ℂ) :=
    { smul g z := ⟨g • z.proj, ρ g z.snd⟩
      one_smul z := by
        show (⟨(1 : G) • z.proj, ρ 1 z.snd⟩ : TotalSpace ℂ fun _ : X => Fin n → ℂ) = z
        rw [one_smul, map_one]
        rfl
      mul_smul g h z := by
        show (⟨(g * h) • z.proj, ρ (g * h) z.snd⟩ : TotalSpace ℂ fun _ : X => Fin n → ℂ) =
          ⟨g • h • z.proj, ρ g (ρ h z.snd)⟩
        rw [mul_smul, map_mul]
        rfl }
  { Fiber := fun _ => Fin n → ℂ
    continuousSMul := ⟨continuous_induced_rng.2 <|
      (continuous_fst.smul (continuous_fst.comp (hz.comp continuous_snd))).prodMk
        (hρ.comp (continuous_fst.prodMk (continuous_snd.comp (hz.comp continuous_snd))))⟩
    exists_linearMap_smul_mk g _ := ⟨ρ g, fun _ => rfl⟩
    exists_trivialization x :=
      ⟨n, Trivialization.ofEquivProd (totalSpaceProd X (Fin n → ℂ)) fun _ => rfl, mem_univ x,
        fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩ }

end Representation

section Unitary

variable (n : ℕ)

/-- The defining representation of `U(n)` on `ℂ^n`. -/
def unitaryRep : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) (Fin n → ℂ) :=
  DistribMulAction.toModuleEnd ℂ (Fin n → ℂ)

/-- The defining representation is continuous. -/
theorem continuous_unitaryRep :
    Continuous fun p : Matrix.unitaryGroup (Fin n) ℂ × (Fin n → ℂ) => unitaryRep n p.1 p.2 :=
  (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd

/-- The determinant representation of `U(n)` on `ℂ`. -/
def unitaryDetRep : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) (Fin 1 → ℂ) :=
  (algebraMap ℂ (Module.End ℂ (Fin 1 → ℂ)) : ℂ →* Module.End ℂ (Fin 1 → ℂ)).comp
    (Matrix.detMonoidHom.comp (Submonoid.subtype _))

/-- The determinant representation is continuous. -/
theorem continuous_unitaryDetRep :
    Continuous fun p : Matrix.unitaryGroup (Fin n) ℂ × (Fin 1 → ℂ) => unitaryDetRep n p.1 p.2 :=
  ((continuous_subtype_val.comp continuous_fst).matrix_det).smul continuous_snd

end Unitary

section Projective

variable {m : ℕ}

/-- Taking the line of a vector other than zero is an open quotient map. -/
theorem isOpenQuotientMap_projectivization_mk :
    IsOpenQuotientMap
      (fun v : {v : Fin (m + 1) → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) := by
  refine ⟨fun x => ⟨⟨x.rep, x.rep_nonzero⟩, x.mk_rep⟩, continuous_quotient_mk', ?_⟩
  intro O hO
  have hc : ∀ c : ℂˣ, Continuous fun v : {v : Fin (m + 1) → ℂ // v ≠ 0} =>
      (⟨c • v.1, (smul_ne_zero_iff_ne c).2 v.2⟩ : {v : Fin (m + 1) → ℂ // v ≠ 0}) := fun c =>
    ((continuous_const_smul c).comp continuous_subtype_val).subtype_mk _
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
  convert isOpen_iUnion fun c : ℂˣ => (hc c).isOpen_preimage O hO using 1
  ext v
  simp only [mem_preimage, mem_iUnion]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨c, hc'⟩ := (Projectivization.mk_eq_mk_iff ℂ w.1 v.1 w.2 v.2).1 h
    exact ⟨c, by convert hw⟩
  · rintro ⟨c, hc'⟩
    exact ⟨_, hc', (Projectivization.mk_eq_mk_iff ℂ _ v.1 _ v.2).2 ⟨c, rfl⟩⟩

/-- The action of `U(m + 1)` on the projective space is continuous. -/
instance continuousSMul_projectivization :
    ContinuousSMul (Matrix.unitaryGroup (Fin (m + 1)) ℂ) (ℙ ℂ (Fin (m + 1) → ℂ)) := by
  refine ⟨?_⟩
  have hq : IsOpenQuotientMap fun p : (Matrix.unitaryGroup (Fin (m + 1)) ℂ) ×
      {v : Fin (m + 1) → ℂ // v ≠ 0} =>
      ((p.1, Projectivization.mk ℂ p.2.1 p.2.2) :
          (Matrix.unitaryGroup (Fin (m + 1)) ℂ) × ℙ ℂ (Fin (m + 1) → ℂ)) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_projectivization_mk
  rw [hq.isQuotientMap.continuous_iff]
  have h : Continuous fun p : (Matrix.unitaryGroup (Fin (m + 1)) ℂ) ×
      {v : Fin (m + 1) → ℂ // v ≠ 0} =>
      (⟨p.1 • p.2.1, (smul_ne_zero_iff_ne p.1).2 p.2.2⟩ : {v : Fin (m + 1) → ℂ // v ≠ 0}) :=
    (((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  exact isOpenQuotientMap_projectivization_mk.continuous.comp h

variable (m) in
/-- The family of the quotients of `ℂ^(m+1)` by its lines. -/
abbrev LineQuotient (x : ℙ ℂ (Fin (m + 1) → ℂ)) : Type := (Fin (m + 1) → ℂ) ⧸ x.submodule

/-- The class of a vector in the quotient by a line, as a point of the total space. -/
noncomputable def quotientPoint (p : ℙ ℂ (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ)) :
    TotalSpace ℂ (LineQuotient m) :=
  ⟨p.1, Submodule.Quotient.mk p.2⟩

/-- Every point of the total space is the class of a vector. -/
theorem surjective_quotientPoint : Function.Surjective (quotientPoint (m := m)) := by
  rintro ⟨x, q⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨(x, v), rfl⟩

/-- The representative of a line with `i`-th coordinate `1`, where there is one. -/
noncomputable def normalVec (i : Fin (m + 1)) (x : ℙ ℂ (Fin (m + 1) → ℂ)) :
    (Fin (m + 1) → ℂ) := (x.rep i)⁻¹ • x.rep

/-- The representative lies on the line. -/
theorem normalVec_mem (i : Fin (m + 1)) (x : ℙ ℂ (Fin (m + 1) → ℂ)) :
    normalVec i x ∈ x.submodule := by
  rw [x.submodule_eq]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The set of the lines with a representative whose `i`-th coordinate is `1`. -/
def affineSet (i : Fin (m + 1)) : Set (ℙ ℂ (Fin (m + 1) → ℂ)) := {x | x.rep i ≠ 0}

/-- The `i`-th coordinate of the representative is `1`. -/
theorem normalVec_self {i : Fin (m + 1)} {x : ℙ ℂ (Fin (m + 1) → ℂ)} (hx : x ∈ affineSet i) :
    normalVec i x i = 1 :=
  inv_mul_cancel₀ hx

/-- Membership for the line of a vector, with the representative. -/
theorem normalVec_mk (i : Fin (m + 1)) (v : {v : Fin (m + 1) → ℂ // v ≠ 0}) :
    (Projectivization.mk ℂ v.1 v.2 ∈ affineSet i ↔ v.1 i ≠ 0) ∧
      normalVec i (Projectivization.mk ℂ v.1 v.2) = (v.1 i)⁻¹ • v.1 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
  constructor
  · show (Projectivization.mk ℂ v.1 v.2).rep i ≠ 0 ↔ _
    rw [← hc]
    exact (smul_ne_zero_iff_ne c).trans Iff.rfl
  · rw [normalVec, ← hc]
    ext j
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_inv]
    rw [mul_mul_mul_comm, inv_mul_cancel₀ c.ne_zero, one_mul]

/-- The sets are open. -/
theorem isOpen_affineSet (i : Fin (m + 1)) : IsOpen (affineSet i) := by
  rw [← isOpenQuotientMap_projectivization_mk.isQuotientMap.isOpen_preimage,
    show (fun v : {v : Fin (m + 1) → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) ⁻¹'
        affineSet i = (fun v : {v : Fin (m + 1) → ℂ // v ≠ 0} => v.1 i) ⁻¹' {0}ᶜ from
      ext fun v => (normalVec_mk i v).1]
  exact isOpen_compl_singleton.preimage ((continuous_apply i).comp continuous_subtype_val)

/-- The representative depends continuously on the line. -/
theorem continuousOn_normalVec (i : Fin (m + 1)) : ContinuousOn (normalVec i) (affineSet i) := by
  rw [isOpenQuotientMap_projectivization_mk.isQuotientMap.continuousOn_isOpen_iff
    (isOpen_affineSet i)]
  exact (((continuous_apply i).comp continuous_subtype_val).continuousOn.inv₀
    fun v hv => (normalVec_mk i v).1.1 hv).smul continuous_subtype_val.continuousOn
    |>.congr fun v _ => (normalVec_mk i v).2

/-- The sets cover the projective space. -/
theorem exists_mem_affineSet (x : ℙ ℂ (Fin (m + 1) → ℂ)) : ∃ i, x ∈ affineSet i := by
  by_contra h
  exact x.rep_nonzero (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)

/-- The topology of the total space: that of the quotient of `ℙ × ℂ^(m+1)`. -/
@[instance_reducible]
noncomputable def lineQuotientTopology : TopologicalSpace (TotalSpace ℂ (LineQuotient m)) :=
  TopologicalSpace.coinduced quotientPoint inferInstance

attribute [local instance] lineQuotientTopology

/-- The projection onto the quotients is an open quotient map. -/
theorem isOpenQuotientMap_quotientPoint : IsOpenQuotientMap (quotientPoint (m := m)) := by
  refine ⟨surjective_quotientPoint, continuous_coinduced_rng, fun O hO => ?_⟩
  refine isOpen_coinduced.2 (isOpen_iff_mem_nhds.2 ?_)
  rintro ⟨x, v'⟩ ⟨⟨x', v⟩, hv, h⟩
  obtain rfl : x' = x := congrArg TotalSpace.proj h
  have hd : v' - v ∈ x'.submodule :=
    (Submodule.Quotient.eq _).1 (eq_of_heq (TotalSpace.mk.inj h).2).symm
  obtain ⟨i, hi⟩ := exists_mem_affineSet x'
  rw [x'.submodule_eq, Submodule.mem_span_singleton] at hd
  obtain ⟨a, ha⟩ := hd
  have hc : ContinuousAt (fun p : ℙ ℂ (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) =>
      (p.1, p.2 - (a * x'.rep i) • normalVec i p.1))
      (x', v') :=
    continuousAt_fst.prodMk (continuousAt_snd.sub
      (((continuousOn_normalVec i).continuousAt ((isOpen_affineSet i).mem_nhds hi)).comp'
        continuousAt_fst |>.const_smul (a * x'.rep i)))
  have he : v' - (a * x'.rep i) • normalVec i x' = v := by
    rw [normalVec, smul_smul, mul_assoc, mul_inv_cancel₀ hi, mul_one, ha, sub_sub_cancel]
  refine Filter.mem_of_superset (hc.preimage_mem_nhds (hO.mem_nhds (by rw [he]; exact hv)))
    fun p hp => ⟨_, hp, congrArg (TotalSpace.mk p.1) ((Submodule.Quotient.eq _).2 ?_)⟩
  rw [sub_sub, ← neg_neg (p.2 - _), neg_sub]
  simpa using Submodule.neg_mem _ (Submodule.smul_mem _ (a * x'.rep i) (normalVec_mem i p.1))

/-- The coordinate of a vector transverse to the representative of a line. -/
noncomputable def affineCoord (i : Fin (m + 1)) (x : ℙ ℂ (Fin (m + 1) → ℂ)) :
    (Fin (m + 1) → ℂ) →ₗ[ℂ] Fin m → ℂ :=
  LinearMap.pi fun j => normalVec i x i • LinearMap.proj (i.succAbove j) -
    normalVec i x (i.succAbove j) • LinearMap.proj i

/-- The line has coordinate zero. -/
theorem submodule_le_ker_affineCoord (i : Fin (m + 1)) (x : ℙ ℂ (Fin (m + 1) → ℂ)) :
    x.submodule ≤ LinearMap.ker (affineCoord i x) := by
  rw [x.submodule_eq, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  ext j
  simp [affineCoord, normalVec]
  ring

/-- The chart of the quotient bundle over the set of an index. -/
noncomputable def quotientChart (i : Fin (m + 1)) :
    Trivialization (Fin m → ℂ) (π ℂ (LineQuotient m)) where
  toFun z := (z.proj, Submodule.liftQ _ (affineCoord i z.proj)
    (submodule_le_ker_affineCoord i z.proj) z.snd)
  invFun p := quotientPoint (p.1, i.insertNth 0 p.2)
  source := π ℂ (LineQuotient m) ⁻¹' affineSet i
  target := affineSet i ×ˢ univ
  map_source' _ hz := ⟨hz, mem_univ _⟩
  map_target' _ hp := hp.1
  left_inv' z hz := by
    obtain ⟨⟨x, v⟩, rfl⟩ := surjective_quotientPoint z
    refine congrArg (TotalSpace.mk x) ((Submodule.Quotient.eq _).2 ?_)
    show i.insertNth 0 (affineCoord i x v) - v ∈ x.submodule
    have hx : normalVec i x i = 1 := normalVec_self hz
    have he : i.insertNth 0 (affineCoord i x v) - v = -(v i) • normalVec i x := by
      funext k
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
      · simp [hx]
      · simp [affineCoord, hx]
        ring
    rw [he]
    exact Submodule.smul_mem _ _ (normalVec_mem i x)
  right_inv' p hp := by
    refine Prod.ext rfl (funext fun j => ?_)
    show affineCoord i p.1 (i.insertNth 0 p.2) j = p.2 j
    simp [affineCoord, normalVec_self hp.1]
  open_source := by
    show IsOpen (π ℂ (LineQuotient m) ⁻¹' affineSet i)
    rw [← isOpenQuotientMap_quotientPoint.isQuotientMap.isOpen_preimage]
    exact (isOpen_affineSet i).preimage continuous_fst
  open_target := (isOpen_affineSet i).prod isOpen_univ
  continuousOn_toFun := by
    rw [isOpenQuotientMap_quotientPoint.isQuotientMap.continuousOn_isOpen_iff]
    · have hn := (continuousOn_normalVec i).comp continuous_fst.continuousOn
        fun (p : ℙ ℂ (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ)) (hp : p.1 ∈ affineSet i) => hp
      refine continuous_fst.continuousOn.prodMk (continuousOn_pi.2 fun j => ?_)
      exact (((continuous_apply i).comp_continuousOn hn).smul
        ((continuous_apply (i.succAbove j)).comp continuous_snd).continuousOn).sub
        (((continuous_apply (i.succAbove j)).comp_continuousOn hn).smul
          ((continuous_apply i).comp continuous_snd).continuousOn)
    · rw [← isOpenQuotientMap_quotientPoint.isQuotientMap.isOpen_preimage]
      exact (isOpen_affineSet i).preimage continuous_fst
  continuousOn_invFun :=
    (isOpenQuotientMap_quotientPoint.continuous.comp (continuous_fst.prodMk
      (continuous_const.finInsertNth i continuous_snd))).continuousOn
  baseSet := affineSet i
  open_baseSet := isOpen_affineSet i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- A unitary matrix carries a line to its image line. -/
theorem submodule_le_comap_smul (g : (Matrix.unitaryGroup (Fin (m + 1)) ℂ)) (x :
    ℙ ℂ (Fin (m + 1) → ℂ)) :
    x.submodule ≤ Submodule.comap (DistribMulAction.toModuleEnd ℂ (Fin (m + 1) → ℂ) g)
        (g • x).submodule := by
  induction x using Projectivization.ind with
  | _ v hv =>
    rw [Projectivization.smul_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_span_singleton_self (g • v)

/-- The linear map of the quotient by a line to that by its image line. -/
noncomputable def smulFibre (g : (Matrix.unitaryGroup (Fin (m + 1)) ℂ)) (x : ℙ ℂ (Fin (m + 1) → ℂ)) :
    LineQuotient m x →ₗ[ℂ] LineQuotient m (g • x) :=
  Submodule.mapQ _ _ (DistribMulAction.toModuleEnd ℂ (Fin (m + 1) → ℂ) g)
      (submodule_le_comap_smul g x)

/-- The unitary group acts on the total space. -/
@[instance_reducible]
noncomputable def lineQuotientAction :
    MulAction (Matrix.unitaryGroup (Fin (m + 1)) ℂ) (TotalSpace ℂ (LineQuotient m)) where
  smul g z := ⟨g • z.proj, smulFibre g z.proj z.snd⟩
  one_smul z := by
    obtain ⟨⟨x, v⟩, rfl⟩ := surjective_quotientPoint z
    show quotientPoint ((1 : (Matrix.unitaryGroup (Fin (m + 1)) ℂ)) • x, (1 :
        (Matrix.unitaryGroup (Fin (m + 1)) ℂ)) • v) = _
    rw [one_smul, one_smul]
  mul_smul g h z := by
    obtain ⟨⟨x, v⟩, rfl⟩ := surjective_quotientPoint z
    show quotientPoint ((g * h) • x, (g * h) • v) = quotientPoint (g • h • x, g • h • v)
    rw [mul_smul, mul_smul]

attribute [local instance] lineQuotientAction

/-- The action on the total space is continuous. -/
theorem continuousSMul_lineQuotient :
    ContinuousSMul (Matrix.unitaryGroup (Fin (m + 1)) ℂ) (TotalSpace ℂ (LineQuotient m)) := by
  refine ⟨?_⟩
  rw [(IsOpenQuotientMap.id.prodMap
    (isOpenQuotientMap_quotientPoint (m := m))).isQuotientMap.continuous_iff]
  exact isOpenQuotientMap_quotientPoint.continuous.comp
    ((continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
        (continuous_snd.comp continuous_snd)))

variable (m) in
/-- The quotient bundle `Q = ℂ^(m+1)/L` of the tautological line bundle `L` on the projective
space of `ℂ^(m+1)`, as a vector bundle with the action of `U(m + 1)`: the fibre over a line is the
quotient by it, the total space has the quotient topology of `ℙ × ℂ^(m+1)`, and `g` carries the
class of `v` to that of `g v`. -/
noncomputable def tautologicalQuotient :
    GVectorBundle.{0, 0, 0} (Matrix.unitaryGroup (Fin (m + 1)) ℂ) (ℙ ℂ (Fin (m + 1) → ℂ)) where
  Fiber := LineQuotient m
  topologicalSpace := lineQuotientTopology
  mulAction := lineQuotientAction
  continuousSMul := continuousSMul_lineQuotient
  exists_linearMap_smul_mk g x := ⟨smulFibre g x, fun _ => rfl⟩
  exists_trivialization x :=
    ⟨m, quotientChart (exists_mem_affineSet x).choose, (exists_mem_affineSet x).choose_spec,
      fun y _ => LinearMap.isLinear (Submodule.liftQ _
        (affineCoord (exists_mem_affineSet x).choose y) (submodule_le_ker_affineCoord _ y))⟩

end Projective

end Topology.GVectorBundle
