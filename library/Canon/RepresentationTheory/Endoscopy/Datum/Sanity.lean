import Canon.RepresentationTheory.Endoscopy.Datum
import Canon.Lemmas.ComplementaryLemmas.Endoscopy.GLThreePoints
import Canon.Lemmas.ComplementaryLemmas.Endoscopy.LinearCentralizer
import Canon.Lemmas.ComplementaryLemmas.Endoscopy.ProjectiveSeparation
import Canon.Lemmas.ComplementaryLemmas.Endoscopy.RootsAtPoint
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix

open MulOpposite
open scoped Pointwise
open scoped TensorProduct

namespace Endoscopy.Sanity

universe u

/-- `ℤ/3`, written multiplicatively; it carries the indiscrete topology here. -/
def I3 : Type := Multiplicative (ZMod 3)

/-- The group structure of `I3`. -/
instance : CommGroup I3 := inferInstanceAs (CommGroup (Multiplicative (ZMod 3)))

/-- Decidable equality on `I3`. -/
instance : DecidableEq I3 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 3)))

/-- The indiscrete topology on `I3`. -/
instance : TopologicalSpace I3 := ⊤

/-- `I3` is indiscrete. -/
instance : IndiscreteTopology I3 := ⟨rfl⟩

/-- Every automorphism of the indiscrete `I3` is continuous. -/
instance : ContinuousConstSMul (MulAut I3) I3 := ⟨fun _ => continuous_top⟩

/-- `Γ = MulAut I3` is discrete. -/
instance : TopologicalSpace (MulAut I3) := ⊥

/-- `Γ = MulAut I3` is discrete. -/
instance : DiscreteTopology (MulAut I3) := ⟨rfl⟩

/-- The generator of `I3`. -/
def g3 : I3 := Multiplicative.ofAdd (1 : ZMod 3)

/-- `g3 ≠ g3⁻¹`. -/
theorem g3_ne_inv : g3 ≠ g3⁻¹ := by decide

/-- `g3 ≠ 1`. -/
theorem g3_ne_one : g3 ≠ 1 := by decide

/-- Every subset of an indiscrete space is preconnected. -/
theorem isPreconnected_indiscrete {Z : Type*} [TopologicalSpace Z] [IndiscreteTopology Z]
    (S : Set Z) : IsPreconnected S := by
  intro u v hu hv _ ⟨x, hxs, hxu⟩ ⟨y, _, hyv⟩
  rcases (IndiscreteTopology.isOpen_iff u).1 hu with rfl | rfl
  · exact absurd hxu (Set.notMem_empty x)
  rcases (IndiscreteTopology.isOpen_iff v).1 hv with rfl | rfl
  · exact absurd hyv (Set.notMem_empty y)
  exact ⟨x, hxs, trivial, trivial⟩

/-- Inner automorphisms are trivial in `Out(H)` (Canon's `OuterMulAut`, the target of `o_H`);
catches `Out(H)` recorded as `Aut(H)` (no quotient by `Inn(H)`).
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
theorem outerMulAut_conj_eq_one {H : Type*} [Group H] (h : H) :
    (QuotientGroup.mk (MulAut.conj h) : OuterMulAut H) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨h, rfl⟩

/-- For a discrete `Ĝ` (e.g. a finite group) the identity component `Ĥ = Z_Ĝ(κ)°` is trivial,
whatever `κ`, although the centraliser need not be.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
theorem endoscopicDual_eq_bot_of_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] (κ : G) : endoscopicDual κ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx
  have hz' : z ∈ connectedComponent (1 : Subgroup.centralizer ({κ} : Set G)) := hz
  rw [connectedComponent_eq_singleton, Set.mem_singleton_iff] at hz'
  simp [hz']

/-- For the connected commutative `I3`, `Ĥ = Ĝ` for every `κ`.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
theorem endoscopicDual_I3 (κ : I3) : endoscopicDual κ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Subgroup.centralizer ({κ} : Set I3) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (mul_comm _ _)
  refine Subgroup.mem_map.mpr ⟨⟨x, hx⟩, ?_, rfl⟩
  have : IndiscreteTopology (Subgroup.centralizer ({κ} : Set I3)) :=
    Topology.IsInducing.subtypeVal.indiscreteTopology
  exact (isPreconnected_indiscrete Set.univ).subset_connectedComponent (Set.mem_univ _)
    (Set.mem_univ _)

/-- At `κ = 1` every `(1, o)` centralises `κ`, so `o_G(1) : π_0(1) → Out(G)` is onto.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
theorem toOut_surjective_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (O : Type*) [Group O] [MulDistribMulAction O G] [ContinuousConstSMul O G] :
    Function.Surjective (ComponentGroup.toOut O (1 : G)) := by
  intro o
  refine ⟨QuotientGroup.mk ⟨SemidirectProduct.inr o, ?_⟩, ?_⟩
  · simp [twistedCentralizer, Subgroup.mem_centralizer_singleton_iff]
  · simp [ComponentGroup.toOut]

/-- `(1, σ) ∈ (Ĝ ⋊ Out(G))_1`. -/
theorem inr_mem_twistedCentralizer_one (σ : MulAut I3) :
    SemidirectProduct.inr σ ∈ twistedCentralizer (MulAut I3) (1 : I3) := by
  simp [twistedCentralizer, Subgroup.mem_centralizer_singleton_iff]

/-- `σ ↦` the class of `(1, σ)` in `π_0(1)`. -/
def clsHom : MulAut I3 →* ComponentGroup (MulAut I3) (1 : I3) :=
  (QuotientGroup.mk' _).comp
    ((SemidirectProduct.inr).codRestrict _ inr_mem_twistedCentralizer_one)

/-- `o_H(1)` sends the class of `(1, inversion)` to the outer class of inversion on `Ĥ = I3`,
which is not inner (`I3` is commutative), so `o_H(1) ≠ 1`.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
theorem toOuterDual_inv_ne_one :
    ComponentGroup.toOuterDual (MulAut I3) (1 : I3) (clsHom (MulEquiv.inv I3)) ≠ 1 := by
  intro h
  let s0 : twistedCentralizer (MulAut I3) (1 : I3) :=
    ⟨SemidirectProduct.inr (MulEquiv.inv I3), inr_mem_twistedCentralizer_one _⟩
  have h' : ((MulAut.conjNormal s0 : MulAut (endoscopicDualIn (MulAut I3) (1 : I3))) :
      OuterMulAut (endoscopicDualIn (MulAut I3) (1 : I3))) = 1 := h
  obtain ⟨m, hm⟩ := (QuotientGroup.eq_one_iff _).mp h'
  have hx1 : SemidirectProduct.inl g3 ∈ twistedCentralizer (MulAut I3) (1 : I3) := by
    simp [twistedCentralizer, Subgroup.mem_centralizer_singleton_iff]
  have hx2 : (⟨SemidirectProduct.inl g3, hx1⟩ : twistedCentralizer (MulAut I3) (1 : I3)) ∈
      endoscopicDualIn (MulAut I3) (1 : I3) :=
    Subgroup.mem_subgroupOf.mpr (Subgroup.mem_map.mpr ⟨g3, by rw [endoscopicDual_I3]; trivial, rfl⟩)
  have key := congrArg (fun y : endoscopicDualIn (MulAut I3) (1 : I3) =>
    ((y : twistedCentralizer (MulAut I3) (1 : I3)) :
      I3 ⋊[MulDistribMulAction.toMulAut (MulAut I3) I3] MulAut I3).left)
    (DFunLike.congr_fun hm ⟨_, hx2⟩)
  obtain ⟨h₀, -, hh₀⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp m.2)
  simp only [MulAut.conj_apply, MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv,
    ← hh₀] at key
  simp [s0, mul_inv_cancel_comm] at key
  revert key
  decide

/-- The torsor `A` attached to `ρ : Γ → A` (pointed description), `Γ` discrete:
`(σ, op a) • p = ρ(σ) p a`. -/
def homTorsor {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] {A : Type*}
    [Group A] (ρ : Γ →* A) : FibreTorsor Γ A where
  P := A
  mulAction :=
    { smul := fun x p => ρ x.1 * p * unop x.2
      one_smul := fun p => show ρ (1 : Γ × Aᵐᵒᵖ).1 * p * unop (1 : Γ × Aᵐᵒᵖ).2 = p by simp
      mul_smul := fun x y p => show ρ (x * y).1 * p * unop (x * y).2 =
          ρ x.1 * (ρ y.1 * p * unop y.2) * unop x.2 by simp [mul_assoc] }
  nonempty := ⟨1⟩
  bijective p := show Function.Bijective fun a : A => ρ 1 * p * unop (op a) by
    simpa using Group.mulLeft_bijective p
  isOpen_stabilizer _ := isOpen_discrete _

/-- The `Out(G)`-torsor of the non-split form of the toy torus `I3`: monodromy `ρ_G = id`, which
hits inversion.
Catalogue: nt-def-endoscopic-datum-2. -/
def torusTorsor : FibreTorsor (MulAut I3) (MulAut I3) := homTorsor (MonoidHom.id _)

/-- The fibre of a torsor is a principal homogeneous space: any two points differ by exactly one
`a`. Catches an action that is only free (not transitive), i.e. a sub-torsor or a disjoint union.
Catalogue: nt-def-endoscopic-datum-2. -/
theorem FibreTorsor.existsUnique_smul {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
    (T : FibreTorsor.{u} Γ A) (p q : T.P) : ∃! a : A, ((1 : Γ), op a) • p = q :=
  (T.bijective p).existsUnique q

/-- The fibre of an `A`-torsor has the cardinality of `A`. Catches a fibre that is a proper
sub-torsor (action only free) or a quotient (action only transitive), or an empty fibre.
Catalogue: nt-def-endoscopic-datum-2. -/
theorem FibreTorsor.card_P {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
    (T : FibreTorsor.{u} Γ A) : Nat.card T.P = Nat.card A :=
  (Nat.card_eq_of_bijective _ (T.bijective T.nonempty.some)).symm

/-- Over an indiscrete `Γ` every torsor has trivial monodromy: the stabiliser of a point is open
and contains `1`, so it is all of `Γ`. Catches a torsor whose monodromy is not continuous.
Catalogue: nt-def-endoscopic-datum-2. -/
theorem FibreTorsor.smul_eq_self_of_indiscrete {Γ A : Type*} [Group Γ] [TopologicalSpace Γ]
    [IndiscreteTopology Γ] [Group A] (T : FibreTorsor.{u} Γ A) (σ : Γ) (p : T.P) :
    ((σ, 1) : Γ × Aᵐᵒᵖ) • p = p := by
  have h1 : (1 : Γ) ∈ {σ : Γ | ((σ, 1) : Γ × Aᵐᵒᵖ) • p = p} := one_smul _ p
  rcases (IndiscreteTopology.isOpen_iff _).1 (T.isOpen_stabilizer p) with h | h
  · exact absurd (h ▸ h1) (Set.notMem_empty _)
  · have hσ : σ ∈ {σ : Γ | ((σ, 1) : Γ × Aᵐᵒᵖ) • p = p} := h ▸ Set.mem_univ σ
    exact hσ

/-- The split datum exists: `κ = 1`, `ρ_κ` trivial, over the trivial torsor (split `G`).
Catalogue: nt-def-endoscopic-datum-2. -/
theorem exists_endoscopicDatum_split {G O : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group O] [MulDistribMulAction O G] [ContinuousConstSMul O G]
    (T : Subgroup G) (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] :
    ∃ E : EndoscopicDatum O T (homTorsor (1 : Γ →* O)), E.κ = 1 :=
  ⟨{ κ := 1, mem_torus := T.one_mem, ρκ := homTorsor (1 : Γ →* ComponentGroup O (1 : G)),
     toHom := ⟨ComponentGroup.toOut O 1, fun x (p : ComponentGroup O (1 : G)) => show
        ComponentGroup.toOut O (1 : G) (1 * p * unop x.2) =
          1 * ComponentGroup.toOut O (1 : G) p * ComponentGroup.toOut O (1 : G) (unop x.2) by
        simp⟩ }, rfl⟩

/-- The map `ρ_κ → ρ_G` of an endoscopic datum is `π_1(X, x)`-equivariant (monodromy of `ρ_κ`
lies over that of `ρ_G`).
Catalogue: nt-def-endoscopic-datum-2. -/
theorem EndoscopicDatum.toHom_monodromy {G O : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group O] [MulDistribMulAction O G] [ContinuousConstSMul O G]
    {T : Subgroup G} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {ρG : FibreTorsor.{u} Γ O}
    (E : EndoscopicDatum O T ρG) (σ : Γ) (p : E.ρκ.P) :
    E.toHom (((σ, 1) : Γ × (ComponentGroup O E.κ)ᵐᵒᵖ) • p) = ((σ, 1) : Γ × Oᵐᵒᵖ) • E.toHom p := by
  simpa using map_smulₛₗ E.toHom (σ, 1) p

/-- Over `ρ_G = id` (monodromy hitting inversion), no endoscopic datum has `κ = g3`: the class
`a` with `p a = σ p` (`σ` = inversion) lies over `q⁻¹ σ q`, `q = ρ_κ → ρ_G` at `p`, which moves
`g3`, while the centraliser of `g3` in `I3 ⋊ Out` lies over automorphisms fixing `g3`.
Catalogue: nt-def-endoscopic-datum-2. -/
theorem endoscopicDatum_kappa_ne_g3
    (E : EndoscopicDatum (MulAut I3) (⊤ : Subgroup I3) (homTorsor (MonoidHom.id (MulAut I3)))) :
    E.κ ≠ g3 := by
  intro hE
  obtain ⟨p⟩ := E.ρκ.nonempty
  obtain ⟨a, ha⟩ := (E.ρκ.bijective p).2
    (((MulEquiv.inv I3, 1) : MulAut I3 × (ComponentGroup (MulAut I3) E.κ)ᵐᵒᵖ) • p)
  let q : MulAut I3 := E.toHom p
  have h1 : @Eq (MulAut I3) (E.toHom (((MulEquiv.inv I3, 1) :
      MulAut I3 × (ComponentGroup (MulAut I3) E.κ)ᵐᵒᵖ) • p))
      (1 * q * ComponentGroup.toOut (MulAut I3) E.κ a) := by
    rw [← ha]
    exact map_smulₛₗ E.toHom ((1 : MulAut I3), op a) p
  have h2 : @Eq (MulAut I3) (E.toHom (((MulEquiv.inv I3, 1) :
      MulAut I3 × (ComponentGroup (MulAut I3) E.κ)ᵐᵒᵖ) • p))
      ((MulEquiv.inv I3 : MulAut I3) * q * 1) :=
    map_smulₛₗ E.toHom (MulEquiv.inv I3, 1) p
  have key : ComponentGroup.toOut (MulAut I3) E.κ a = q⁻¹ * (MulEquiv.inv I3 : MulAut I3) * q := by
    have h : (MulEquiv.inv I3 : MulAut I3) * q = q * ComponentGroup.toOut (MulAut I3) E.κ a := by
      simpa only [mul_one, one_mul] using h2.symm.trans h1
    rw [mul_assoc, h, inv_mul_cancel_left]
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective a
  have hr : (s : I3 ⋊[MulDistribMulAction.toMulAut (MulAut I3) I3] MulAut I3).right • E.κ =
      E.κ⁻¹ := by
    change ComponentGroup.toOut (MulAut I3) E.κ (QuotientGroup.mk s) • E.κ = _
    rw [key]
    show q.symm ((q E.κ)⁻¹) = E.κ⁻¹
    rw [map_inv, MulEquiv.symm_apply_apply]
  have hc := congrArg SemidirectProduct.left (Subgroup.mem_centralizer_iff.mp s.2 _ rfl)
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    map_one, MulAut.one_apply, MulDistribMulAction.toMulAut_apply,
    MulDistribMulAction.toMulEquiv_apply] at hc
  rw [hr, mul_comm E.κ] at hc
  exact g3_ne_inv (hE ▸ mul_left_cancel hc)

/-- The split pointed datum `(1, 1)` of the split group exists.
Catalogue: nt-def-pointed-endoscopic-datum. -/
theorem exists_pointedEndoscopicDatum_split {G O : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group O] [MulDistribMulAction O G] [ContinuousConstSMul O G]
    (T : Subgroup G) (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] :
    ∃ D : PointedEndoscopicDatum O T (1 : Γ →* O), D.κ = 1 :=
  ⟨⟨1, T.one_mem, 1, isOpen_discrete _, MonoidHom.comp_one _⟩, rfl⟩

/-- Over `ρ_G^• = id` (monodromy hitting inversion), no pointed datum has `κ = g3`: the
centraliser of `g3` in `I3 ⋊ Out` lies over `{1}`, as inversion moves `g3`.
Catalogue: nt-def-pointed-endoscopic-datum. -/
theorem pointedEndoscopicDatum_kappa_ne_g3
    (D : PointedEndoscopicDatum (MulAut I3) (⊤ : Subgroup I3) (MonoidHom.id (MulAut I3))) :
    D.κ ≠ g3 := by
  intro hD
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective (D.ρκ (MulEquiv.inv I3))
  have h1 := DFunLike.congr_fun D.toOut_comp (MulEquiv.inv I3)
  rw [MonoidHom.comp_apply, ← hs] at h1
  simp [ComponentGroup.toOut] at h1
  have h2 := congrArg SemidirectProduct.left (Subgroup.mem_centralizer_iff.mp s.2 _ rfl)
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    map_one, MulAut.one_apply, MulDistribMulAction.toMulAut_apply,
    MulDistribMulAction.toMulEquiv_apply] at h2
  rw [h1, show (MulEquiv.inv I3 : MulAut I3) • D.κ = D.κ⁻¹ from rfl, mul_comm D.κ] at h2
  exact g3_ne_inv (hD ▸ mul_left_cancel h2)

abbrev torusDatum : PointedEndoscopicDatum (MulAut I3) (⊤ : Subgroup I3) (MonoidHom.id _) :=
  ⟨1, Subgroup.mem_top _, clsHom, isOpen_discrete _, MonoidHom.ext fun _ => rfl⟩

/-- The endoscopic group of `torusDatum` is the non-split form: `ρ_H^•(inversion) ≠ 1`.
Catalogue: nt-con-endoscopic-group. -/
theorem torusDatum_outerAction_ne_one : torusDatum.outerAction (MulEquiv.inv I3) ≠ 1 :=
  toOuterDual_inv_ne_one

abbrev torusDatumTorsor : EndoscopicDatum (MulAut I3) (⊤ : Subgroup I3)
    (homTorsor (MonoidHom.id (MulAut I3))) where
  κ := 1
  mem_torus := Subgroup.mem_top _
  ρκ := homTorsor clsHom
  toHom := ⟨ComponentGroup.toOut (MulAut I3) (1 : I3),
    fun x (p : ComponentGroup (MulAut I3) (1 : I3)) => show
    ComponentGroup.toOut (MulAut I3) (1 : I3) (clsHom x.1 * p * unop x.2) =
      x.1 * ComponentGroup.toOut (MulAut I3) (1 : I3) p *
        ComponentGroup.toOut (MulAut I3) (1 : I3) (unop x.2) by
    rw [map_mul, map_mul]; rfl⟩

/-- The split form (trivial `Out(H)`-torsor) is not the endoscopic group of `torusDatumTorsor`:
its monodromy would have to be `o_H ∘ ρ_κ^•`, which is nontrivial.
Catalogue: nt-con-endoscopic-group. -/
theorem not_isEndoscopicGroup_split :
    ¬ torusDatumTorsor.IsEndoscopicGroup (homTorsor (1 : MulAut I3 →* _)) := by
  rintro ⟨f⟩
  let f' : ComponentGroup (MulAut I3) (1 : I3) →
      OuterMulAut (endoscopicDualIn (MulAut I3) (1 : I3)) := f
  have e1 : f' (clsHom (MulEquiv.inv I3) * 1 * 1) =
      1 * f' 1 * ComponentGroup.toOuterDual (MulAut I3) (1 : I3) 1 :=
    map_smulₛₗ f (MulEquiv.inv I3, 1) (1 : ComponentGroup (MulAut I3) (1 : I3))
  have e2 : f' (clsHom 1 * 1 * clsHom (MulEquiv.inv I3)) =
      1 * f' 1 * ComponentGroup.toOuterDual (MulAut I3) (1 : I3) (clsHom (MulEquiv.inv I3)) :=
    map_smulₛₗ f (1, op (clsHom (MulEquiv.inv I3))) (1 : ComponentGroup (MulAut I3) (1 : I3))
  simp only [mul_one, one_mul, map_one] at e1 e2
  exact toOuterDual_inv_ne_one (mul_left_cancel (e2.symm.trans (e1.trans (mul_one _).symm)))

/-- The torsor of `ρ_H^• = o_H ∘ ρ_κ^•` is the endoscopic group of `torusDatumTorsor`: `o_H(κ)`
itself is the equivariant map. Catches a predicate that no torsor satisfies.
Catalogue: nt-con-endoscopic-group. -/
theorem isEndoscopicGroup_torus :
    torusDatumTorsor.IsEndoscopicGroup (homTorsor torusDatum.outerAction) :=
  ⟨⟨ComponentGroup.toOuterDual (MulAut I3) (1 : I3),
    fun x (p : ComponentGroup (MulAut I3) (1 : I3)) => show
    ComponentGroup.toOuterDual (MulAut I3) (1 : I3) (clsHom x.1 * p * unop x.2) =
      ComponentGroup.toOuterDual (MulAut I3) (1 : I3) (clsHom x.1) *
        ComponentGroup.toOuterDual (MulAut I3) (1 : I3) p *
          ComponentGroup.toOuterDual (MulAut I3) (1 : I3) (unop x.2) by
    rw [map_mul, map_mul]⟩⟩

/-- `S₃ × S₃`, as `Fin 2 → S₃`; it carries the indiscrete topology here. -/
def S3sq : Type := Fin 2 → Equiv.Perm (Fin 3)

/-- The group structure of `S3sq`. -/
instance : Group S3sq := inferInstanceAs (Group (Fin 2 → Equiv.Perm (Fin 3)))

/-- Decidable equality on `S3sq`. -/
instance : DecidableEq S3sq := inferInstanceAs (DecidableEq (Fin 2 → Equiv.Perm (Fin 3)))

/-- The indiscrete topology on `S3sq`. -/
instance : TopologicalSpace S3sq := ⊤

/-- `S3sq` is indiscrete. -/
instance : IndiscreteTopology S3sq := ⟨rfl⟩

/-- `S3sq` is a topological group. -/
instance : IsTopologicalGroup S3sq where
  continuous_mul := continuous_top
  continuous_inv := continuous_top

/-- `S₂` acts on `S₃ × S₃` by permuting the factors. -/
instance : MulDistribMulAction (Equiv.Perm (Fin 2)) S3sq := arrowMulDistribMulAction

/-- The swap of the factors is continuous. -/
instance : ContinuousConstSMul (Equiv.Perm (Fin 2)) S3sq := ⟨fun _ => continuous_top⟩

/-- `Γ = S₂` is discrete. -/
instance : TopologicalSpace (Equiv.Perm (Fin 2)) := ⊥

/-- `Γ = S₂` is discrete. -/
instance : DiscreteTopology (Equiv.Perm (Fin 2)) := ⟨rfl⟩

/-- `κ = (s, s)`, `s = (0 1)`. -/
def κ0 : S3sq := fun _ => Equiv.swap 0 1

/-- `(1 2, 1 2)`, which does not commute with `κ`. -/
def t0 : S3sq := fun _ => Equiv.swap 1 2

/-- `(1, σ) ∈ (Ĝ ⋊ S₂)_κ`, as `σ` fixes `κ = (s, s)`. -/
theorem inr_mem_twistedCentralizer_κ0 (σ : Equiv.Perm (Fin 2)) :
    SemidirectProduct.inr σ ∈ twistedCentralizer (Equiv.Perm (Fin 2)) κ0 := by
  rw [twistedCentralizer, Subgroup.mem_centralizer_singleton_iff]
  ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.left_inl,
      SemidirectProduct.right_inr, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply, one_mul]
    rfl
  · simp

/-- `σ ↦` the class of `(1, σ)` in `π_0(κ)`. -/
def clsS : Equiv.Perm (Fin 2) →* ComponentGroup (Equiv.Perm (Fin 2)) κ0 :=
  (QuotientGroup.mk' _).comp
    ((SemidirectProduct.inr).codRestrict _ inr_mem_twistedCentralizer_κ0)

/-- The pointed datum `κ = (s, s)` of `Ĝ = S₃ × S₃` (indiscrete) with `Out = S₂` swapping the
factors, over `ρ_G^• = id`, with `ρ_κ^• = σ ↦ [(1, σ)]`: `κ ≠ 1`, `Ĥ = ⟨s⟩ × ⟨s⟩ ≠ Ĝ`,
`π_0(κ) ≅ C₂`. -/
abbrev s3Datum :
    PointedEndoscopicDatum (Equiv.Perm (Fin 2)) (⊤ : Subgroup S3sq) (MonoidHom.id _) :=
  ⟨κ0, Subgroup.mem_top _, clsS, isOpen_discrete _, MonoidHom.ext fun _ => rfl⟩

/-- The (unpointed) datum of `s3Datum`: `ρ_κ`, `ρ_G` the torsors of `ρ_κ^•`, `id`, and
`o_G(κ) : ρ_κ → ρ_G`. -/
abbrev s3DatumTorsor : EndoscopicDatum (Equiv.Perm (Fin 2)) (⊤ : Subgroup S3sq)
    (homTorsor (MonoidHom.id (Equiv.Perm (Fin 2)))) where
  κ := κ0
  mem_torus := Subgroup.mem_top _
  ρκ := homTorsor clsS
  toHom := ⟨ComponentGroup.toOut (Equiv.Perm (Fin 2)) κ0,
    fun x (p : ComponentGroup (Equiv.Perm (Fin 2)) κ0) => show
    ComponentGroup.toOut (Equiv.Perm (Fin 2)) κ0 (clsS x.1 * p * unop x.2) =
      x.1 * ComponentGroup.toOut (Equiv.Perm (Fin 2)) κ0 p *
        ComponentGroup.toOut (Equiv.Perm (Fin 2)) κ0 (unop x.2) by
    rw [map_mul, map_mul]; rfl⟩

/-- `κ = (s, s) ≠ 1`. -/
theorem κ0_ne_one : κ0 ≠ 1 := by decide

/-- `Ĥ ≠ Ĝ` at `κ = (s, s)`: `(1 2, 1 2)` does not centralise `κ`. -/
theorem endoscopicDual_κ0_ne_top : endoscopicDual κ0 ≠ ⊤ := by
  intro h
  have hx : t0 ∈ endoscopicDual κ0 := h ▸ Subgroup.mem_top _
  obtain ⟨z, -, hz⟩ := Subgroup.mem_map.mp hx
  have hc := Subgroup.mem_centralizer_singleton_iff.mp z.2
  rw [show (z : S3sq) = t0 from hz] at hc
  revert hc
  decide

/-- `π_0(κ)` is nontrivial at `κ = (s, s)`: `o_G(κ)` maps `[(1, σ)]` to `σ`. -/
theorem nontrivial_componentGroup_κ0 : Nontrivial (ComponentGroup (Equiv.Perm (Fin 2)) κ0) :=
  ⟨⟨clsS (Equiv.swap 0 1), 1, fun h => by
    have h' := congrArg (ComponentGroup.toOut (Equiv.Perm (Fin 2)) κ0) h
    rw [map_one] at h'
    exact absurd h' (by decide)⟩⟩

/-- `s3Datum` is not the principal datum: `κ ≠ 1`, `Ĥ ≠ Ĝ`, `π_0(κ)` nontrivial, and
`ρ_κ^•` injective (here an isomorphism onto `π_0(κ) ≅ C₂`).
Catalogue: nt-def-pointed-endoscopic-datum. -/
theorem s3Datum_nondegenerate :
    s3Datum.κ ≠ 1 ∧ endoscopicDual s3Datum.κ ≠ ⊤ ∧
      Nontrivial (ComponentGroup (Equiv.Perm (Fin 2)) s3Datum.κ) ∧
        Function.Injective s3Datum.ρκ :=
  ⟨κ0_ne_one, endoscopicDual_κ0_ne_top, nontrivial_componentGroup_κ0,
    Function.LeftInverse.injective (g := ComponentGroup.toOut (Equiv.Perm (Fin 2)) κ0)
      fun _ => rfl⟩

/-- `s3DatumTorsor` is not the principal datum: `κ ≠ 1`, `Ĥ ≠ Ĝ`, `π_0(κ)` nontrivial.
Catalogue: nt-def-endoscopic-datum-2. -/
theorem s3DatumTorsor_nondegenerate :
    s3DatumTorsor.κ ≠ 1 ∧ endoscopicDual s3DatumTorsor.κ ≠ ⊤ ∧
      Nontrivial (ComponentGroup (Equiv.Perm (Fin 2)) s3DatumTorsor.κ) :=
  ⟨κ0_ne_one, endoscopicDual_κ0_ne_top, nontrivial_componentGroup_κ0⟩

section Elliptic

variable {G O : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group O]
  [MulDistribMulAction O G] [ContinuousConstSMul O G] {T : Subgroup G} {Γ : Type*} [Group Γ]
  [TopologicalSpace Γ] {ρG : Γ →* O} (D : PointedEndoscopicDatum O T ρG)

/-- If `Ĥ = Ĝ` then `H` is elliptic, whatever the centre of `G`: a torus is an elliptic endoscopic
group of itself.
Catalogue: nt-def-elliptic-endoscopic-group-2. -/
theorem isEllipticDual_of_eq_top (h : endoscopicDual D.κ = ⊤) : IsEllipticDual D := by
  refine (connectedComponentIn_subset _ _).trans fun z hz => Subgroup.mem_center_iff.2 fun g => ?_
  have hg : g ∈ endoscopicDual D.κ := h ▸ Subgroup.mem_top g
  obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.1 hg
  have hx : SemidirectProduct.inl (g' : G) ∈ twistedCentralizer O D.κ := by
    rw [twistedCentralizer, Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul,
      Subgroup.mem_centralizer_singleton_iff.1 g'.2]
  have := hz.2 ⟨_, hx⟩ ⟨1, by
    rw [map_one, eq_comm, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨_, hg, rfl⟩)⟩
  rw [← map_mul, ← map_mul] at this
  exact SemidirectProduct.inl_injective this

/-- `H` is elliptic when `Z(Ĥ)^Γ` is finite.
Catalogue: nt-def-elliptic-endoscopic-group-2. -/
theorem isEllipticDual_of_finite [T1Space G] (h : {z | z ∈ endoscopicDual D.κ ∧
    ∀ x : twistedCentralizer O D.κ, (x : ComponentGroup O D.κ) ∈ D.ρκ.range →
      x.1 * .inl z = .inl z * x.1}.Finite) : IsEllipticDual D := by
  intro z hz
  have hs := Set.not_nontrivial_iff.1 fun hn =>
    isPreconnected_connectedComponentIn.infinite_of_nontrivial hn
      (h.subset (connectedComponentIn_subset _ 1))
  rw [hs hz (mem_connectedComponentIn ⟨one_mem _, fun x _ => by rw [map_one, mul_one, one_mul]⟩)]
  exact one_mem _

/-- The inclusion `Z(Ĥ) → Ĝ`. -/
def centerIncl (κ : G) : Subgroup.center (endoscopicDual κ) →* G :=
  (endoscopicDual κ).subtype.comp (Subgroup.center _).subtype

/-- For trivial `ρ_κ^•` the group `Z(Ĥ)^Γ` is all of `Z(Ĥ)`. -/
theorem range_centerIncl (hρ : D.ρκ = 1) :
    {z | z ∈ endoscopicDual D.κ ∧ ∀ x : twistedCentralizer O D.κ,
      (x : ComponentGroup O D.κ) ∈ D.ρκ.range → x.1 * .inl z = .inl z * x.1} =
        Set.range (centerIncl D.κ) := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨⟨⟨z, hz⟩, Subgroup.mem_center_iff.2 fun g => Subtype.ext ?_⟩, rfl⟩
    obtain ⟨g', hg', hg⟩ := Subgroup.mem_map.1 g.2
    have hx : SemidirectProduct.inl (g : G) ∈ twistedCentralizer O D.κ := by
      rw [← hg, twistedCentralizer, Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul]
      exact congrArg _ (Subgroup.mem_centralizer_singleton_iff.1 g'.2)
    have := h ⟨_, hx⟩ ⟨1, by
      rw [map_one, eq_comm, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨_, g.2, rfl⟩)⟩
    rw [← map_mul, ← map_mul] at this
    exact SemidirectProduct.inl_injective this
  · rintro ⟨⟨⟨z, hz⟩, hc⟩, rfl⟩
    refine ⟨hz, fun x hx => ?_⟩
    rw [hρ, MonoidHom.range_one, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hx
    obtain ⟨h, hh, hx⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hx)
    rw [← hx, ← map_mul, ← map_mul]
    exact congrArg _ (congrArg Subtype.val (Subgroup.mem_center_iff.1 hc ⟨h, hh⟩))

/-- The condition of the source: for `G` semisimple (`Z(Ĝ)` finite) and trivial `ρ_κ^•`, `H` is
elliptic exactly when it is semisimple, the identity component of `Z(Ĥ)` being trivial.
Catalogue: nt-def-elliptic-endoscopic-group-2. -/
theorem isEllipticDual_iff_of_split [T1Space G] (hρ : D.ρκ = 1)
    (hZ : (Subgroup.center G : Set G).Finite) : IsEllipticDual D ↔
      Subgroup.connectedComponentOfOne (Subgroup.center (endoscopicDual D.κ)) = ⊥ := by
  have hi : Topology.IsInducing (centerIncl D.κ) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [IsEllipticDual, range_centerIncl D hρ]
  constructor
  · intro h
    refine (Subgroup.eq_bot_iff_forall _).2 fun c hc => ?_
    have hc' : IsPreconnected (centerIncl D.κ '' connectedComponent 1) :=
      isPreconnected_connectedComponent.image _ hi.continuous.continuousOn
    have := Set.not_nontrivial_iff.1 fun hn => hc'.infinite_of_nontrivial hn (hZ.subset
      ((hc'.subset_connectedComponentIn ⟨1, mem_connectedComponent, map_one _⟩
        (Set.image_subset_range _ _)).trans h))
    exact Subtype.ext (Subtype.ext (this ⟨c, hc, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩))
  · intro h z hz
    have h1 : (1 : G) ∈ Set.range (centerIncl D.κ) := ⟨1, map_one _⟩
    have hp : IsPreconnected
        (centerIncl D.κ ⁻¹' connectedComponentIn (Set.range (centerIncl D.κ)) 1) := by
      rw [← hi.isPreconnected_image, Set.image_preimage_eq_of_subset
        (connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn
    obtain ⟨c, rfl⟩ := connectedComponentIn_subset _ _ hz
    have hc : c ∈ Subgroup.connectedComponentOfOne (Subgroup.center (endoscopicDual D.κ)) :=
      hp.subset_connectedComponent (by
        rw [Set.mem_preimage, map_one]
        exact mem_connectedComponentIn h1) hz
    rw [h, Subgroup.mem_bot] at hc
    rw [hc, map_one]
    exact one_mem _

end Elliptic

section NormOneTorus

open ComplementaryLemmas.ProjectiveTorus

/-- The class of `w` in `(Ĝ ⋊ Out(G))_κ`, for `Ĝ = PGL₂(ℂ)`, `κ = [diag(1, -1)]`. -/
theorem inl_swap_mem : SemidirectProduct.inl (QuotientGroup.mk swap : PGL2) ∈
    twistedCentralizer (⊥ : Subgroup (MulAut PGL2)) kappa := by
  rw [twistedCentralizer, Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul,
    Subgroup.mem_centralizer_singleton_iff.1 mk_swap_mem]

/-- The norm-one torus of a quadratic extension is an elliptic endoscopic group of `SL₂`, although
its dual group `T̂ = ℂˣ` is not semisimple: `Ĝ = PGL₂(ℂ)`, `κ = [diag(1, -1)]`, and the generator of
`Γ = ℤ` goes to the component of `(Ĝ ⋊ Out(G))_κ` that acts on `T̂` by inversion, so `Z(Ĥ)^Γ` has
the two elements `1` and `κ`.
Catalogue: nt-def-elliptic-endoscopic-group-2. -/
theorem exists_isEllipticDual_normOneTorus :
    ∃ D : PointedEndoscopicDatum (⊥ : Subgroup (MulAut PGL2)) torusHom.range
      (1 : Multiplicative ℤ →* (⊥ : Subgroup (MulAut PGL2))),
        D.κ = kappa ∧ IsEllipticDual D := by
  refine ⟨⟨kappa, ⟨-1, rfl⟩, zpowersHom _ (QuotientGroup.mk ⟨_, inl_swap_mem⟩), isOpen_discrete _,
    MonoidHom.ext fun _ => Subsingleton.elim _ _⟩, rfl, isEllipticDual_of_finite _
      ((Set.toFinite {1, kappa}).subset fun z hz => ?_)⟩
  refine eq_one_or_eq_kappa (map_connectedComponentOfOne_centralizer.le hz.1) ?_
  have := hz.2 ⟨_, inl_swap_mem⟩ ⟨Multiplicative.ofAdd 1, by simp⟩
  rw [← map_mul, ← map_mul] at this
  exact SemidirectProduct.inl_injective this

/-- The split torus is not an elliptic endoscopic group of `SL₂`: the same `κ` with trivial
`ρ_κ^•`.
Catalogue: nt-def-elliptic-endoscopic-group-2. -/
theorem not_isEllipticDual_splitTorus {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {ρG : Γ →* (⊥ : Subgroup (MulAut PGL2))} (D : PointedEndoscopicDatum _ torusHom.range ρG)
    (hκ : D.κ = kappa) (hρ : D.ρκ = 1) : ¬ IsEllipticDual D := by
  obtain ⟨κ, hT, ρκ, ho, hO⟩ := D
  obtain rfl : κ = kappa := hκ
  obtain rfl : ρκ = 1 := hρ
  intro h
  refine not_range_torusHom_subset_center (Set.Subset.trans ?_ h)
  have hp : IsPreconnected (torusHom.range : Set PGL2) := by
    have := isPreconnected_units.image _ continuous_torusHom.continuousOn
    rwa [Set.image_univ] at this
  refine hp.subset_connectedComponentIn (one_mem _) fun z hz => ⟨?_, fun x hx => ?_⟩
  · exact map_connectedComponentOfOne_centralizer.ge hz
  · rw [MonoidHom.range_one, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hx
    obtain ⟨h, hh, hx⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hx)
    obtain ⟨s, rfl⟩ := map_connectedComponentOfOne_centralizer.le hh
    obtain ⟨t, rfl⟩ := hz
    rw [← hx, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]

end NormOneTorus

section DualGroup

open HopfAlgebra

variable {G : Type*} [Group G] [TopologicalSpace G] {T : Subgroup G} {ι X Y : Type*} [Finite ι]
  [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] {P : RootDatum ι X Y}
  (D : ComplementaryLemmas.DualGroup T P)

/-- `T̂` consists of the elements `torusPoint t`. -/
theorem exists_torusPoint_eq {g : G} (hg : g ∈ T) : ∃ t, D.torusPoint t = g := by
  obtain ⟨t, ht⟩ := (D.mem_torus g).1 hg
  exact ⟨t, D.points.symm_apply_eq.2 ht.symm⟩

/-- An element of `T̂` is determined by the values of the characters `y ∈ Y`.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
theorem torusPoint_injective : Function.Injective D.torusPoint := fun t t' h =>
  MonoidHom.ext fun y => by
  obtain ⟨f, hf⟩ := D.split.torus_surjective (AddMonoidAlgebra.single y.toAdd 1)
  have h' := congrArg (fun p : Points ℂ D.Hopf ℂ => p.val.ofConv f) (D.points.symm.injective h)
  change AddMonoidAlgebra.lift ℂ ℂ Y t (D.split.torus f) =
    AddMonoidAlgebra.lift ℂ ℂ Y t' (D.split.torus f) at h'
  simpa [hf] using h'

/-- The trivial character of `Y` is the unit of `T̂`. -/
theorem torusPoint_one : D.torusPoint 1 = 1 :=
  D.points.symm_apply_eq.2 ((HopfAlgebra.torusPoint_one D.split.torus).trans (map_one _).symm)

end DualGroup

section Invariants

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {O : Type*} [Group O]
  [MulDistribMulAction O G] [ContinuousConstSMul O G] {T : Subgroup G} {Γ : Type*} [Group Γ]
  [TopologicalSpace Γ] {ρG : FibreTorsor.{u} Γ O} {E : EndoscopicDatum O T ρG}
  {k ι X Y : Type*} [CommRing k] [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {P : RootPairing ι ℤ X Y} {μ : O →* P.Aut} (S : ChevalleyPresentation E P μ)

include S in
/-- `κ` is a point of `T̂`. -/
theorem exists_torusPoint_eq_kappa : ∃ t, S.dual.torusPoint t = E.κ :=
  exists_torusPoint_eq S.dual E.mem_torus

/-- For `κ = 1` the group `H` is `G`: `Φ_H = Φ`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem ΦH_eq_univ [Fintype ι] (h : E.κ = 1) : S.ΦH = Finset.univ :=
  Finset.eq_univ_of_forall fun i =>
    (S.mem_ΦH 1 ((torusPoint_one S.dual).trans h.symm) i).2 rfl

/-- `Φ_H` is a root subsystem: closed under the reflections `s_α`, `α ∈ Φ_H`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem reflectionPerm_mem (i j : ι) (hi : i ∈ S.ΦH) (hj : j ∈ S.ΦH) :
    P.reflectionPerm i j ∈ S.ΦH := by
  obtain ⟨t, ht⟩ := exists_torusPoint_eq_kappa S
  rw [S.mem_ΦH t ht] at hi hj ⊢
  have hu : ∀ y, t y = ((t.toHomUnits y : ℂˣ) : ℂ) := fun _ => rfl
  rw [hu, Units.val_eq_one] at hi hj ⊢
  exact ComplementaryLemmas.RootsAtPoint.apply_coroot_reflectionPerm P t.toHomUnits hi hj

/-- The action `w_a · μ(o_G(κ) a)` of `a ∈ π_0(κ)` on `T̂` fixes `κ`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem autTorusPoint_eq_kappa (a : ComponentGroup O E.κ) {t : Multiplicative Y →* ℂ}
    (ht : S.dual.torusPoint t = E.κ) : S.dual.autTorusPoint
      (((S.s a).left : P.Aut) * μ (ComponentGroup.toOut O E.κ a)) t = E.κ := by
  obtain ⟨x, -, hx⟩ := S.exists_conj a
  have h := hx t
  rw [ht, Subgroup.mem_centralizer_singleton_iff.1 x.2] at h
  exact (SemidirectProduct.inl_injective (mul_right_cancel h)).symm

/-- `w_a · μ(o_G(κ) a)` preserves `Φ_H`, since it fixes `κ`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem smul_mem (a : ComponentGroup O E.κ) (i : ι) (hi : i ∈ S.ΦH) :
    (((S.s a).left : P.Aut) * μ (ComponentGroup.toOut O E.κ a)) • i ∈ S.ΦH := by
  obtain ⟨t, ht⟩ := exists_torusPoint_eq_kappa S
  have h := torusPoint_injective S.dual ((autTorusPoint_eq_kappa S a ht).trans ht.symm)
  rw [S.mem_ΦH t ht] at hi ⊢
  have hu : ∀ y, t y = ((t.toHomUnits y : ℂˣ) : ℂ) := fun _ => rfl
  rw [hu, Units.val_eq_one] at hi ⊢
  exact (ComplementaryLemmas.RootsAtPoint.apply_coroot_smul P t.toHomUnits
    (g := ((S.s a).left : P.Aut) * μ (ComponentGroup.toOut O E.κ a))
    (fun y => Units.ext (DFunLike.congr_fun h (Multiplicative.ofAdd y))) i).2 hi

open HopfAlgebra in
/-- `Φ_H` is the set of roots of `H`: `α ∈ Φ_H` exactly when the root subgroup of `Ĝ` for the
coroot `α^∨` lies in `Ĥ`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem mem_ΦH_iff_rootPoint_mem (i : ι) {u : S.dual.Hopf →ₐ[ℂ] Polynomial ℂ}
    (hu : IsRootHom (S.dual.split.torus : S.dual.Hopf →ₐ[ℂ] AddMonoidAlgebra ℂ Y) (P.coroot i) u) :
    i ∈ S.ΦH ↔ ∀ z : ℂ, S.dual.points.symm (rootPoint u z) ∈ endoscopicDual E.κ := by
  obtain ⟨t, ht⟩ := exists_torusPoint_eq_kappa S
  have hc (z : ℂ) : E.κ * S.dual.points.symm (rootPoint u z) * E.κ⁻¹ =
      S.dual.points.symm (rootPoint u (t (.ofAdd (P.coroot i)) * z)) := by
    rw [← ht, ← hu.conj_rootPoint, map_mul, map_mul, map_inv]
    rfl
  rw [S.mem_ΦH t ht]
  constructor
  · intro h z
    have hz (z : ℂ) : S.dual.points.symm (rootPoint u z) ∈ Subgroup.centralizer {E.κ} := by
      rw [Subgroup.mem_centralizer_singleton_iff, eq_comm, ← mul_inv_eq_iff_eq_mul, hc, h, one_mul]
    have hcont : Continuous fun z : ℂ => S.dual.points.symm (rootPoint u z) := by
      refine S.dual.isInducing_points.continuous_iff.2 (continuous_pi fun f => ?_)
      simp only [Function.comp_def, MulEquiv.apply_symm_apply]
      exact (u f).continuous_aeval
    have hp := (isPreconnected_univ (α := ℂ)).image
      (fun z => (⟨_, hz z⟩ : Subgroup.centralizer {E.κ})) (hcont.subtype_mk _).continuousOn
    refine Subgroup.mem_map.2 ⟨⟨_, hz z⟩, hp.subset_connectedComponent ⟨0, trivial, Subtype.ext ?_⟩
      ⟨z, trivial, rfl⟩, rfl⟩
    show S.dual.points.symm (rootPoint u 0) = 1
    rw [hu.rootPoint_zero, map_one]
  · intro h
    obtain ⟨g, -, hg⟩ := Subgroup.mem_map.1 (h 1)
    have h1 := Subgroup.mem_centralizer_singleton_iff.1 g.2
    rw [show (g : G) = _ from hg, eq_comm, ← mul_inv_eq_iff_eq_mul, hc, mul_one] at h1
    obtain ⟨f, hf⟩ := hu.1 Polynomial.X
    have h2 := congrArg (fun p : Points ℂ S.dual.Hopf ℂ => p.val.ofConv f)
      (S.dual.points.symm.injective h1)
    change Polynomial.aeval _ (u f) = Polynomial.aeval _ (u f) at h2
    simpa [hf] using h2

omit [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] in
/-- `g · dα = d(gα)` for `g ∈ Aut(Φ)` acting on `k[t]`. -/
theorem symAction_root (g : P.Aut) (i : ι) :
    P.symAction k g (SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root i)) =
      SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root (g • i)) := by
  show SymmetricAlgebra.lift _ _ = _
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  exact congrArg _ (congrArg _ (RootPairing.Equiv.root_indexEquiv_eq_smul (P := P) i g).symm)

omit [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] in
/-- `Aut(Φ)` permutes the root forms: `g · dα = d(gα)`, so `g` fixes `∏_{α ∈ s} dα` when it
stabilises `s`.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
theorem symAction_rootProduct (g : P.Aut) (s : Finset ι) (hs : ∀ i, g • i ∈ s ↔ i ∈ s) :
    P.symAction k g (P.rootProduct k s) = P.rootProduct k s := by
  rw [RootPairing.rootProduct, map_prod]
  exact (Finset.prod_equiv (MulAction.toPerm g) (fun i => (hs i).symm)
    fun i _ => symAction_root g i).trans rfl

/-- The action of `(w, a)` on `A` unfolded. -/
theorem act_apply (g : P.weylGroup ⋊[S.ψ] ComponentGroup O E.κ) (f : E.coordRing k X)
    (p : E.ρκ.P) : S.act k g f p = P.symAction k ((g.left : P.Aut) *
      μ (ComponentGroup.toOut O E.κ g.right)) (f (((1 : Γ), op g.right) • p)) := rfl

/-- A function moved by an element of `π_0(κ)` (not only of `W`) is not on `c̄`: the GIT
quotient is by all of `W ⋊ π_0(κ)`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem notMem_chevalleyRing_of_pi0 (p : ComponentGroup O E.κ) (x : E.coordRing k X)
    (hx : S.act k (SemidirectProduct.inr p) x ≠ x) : x ∉ S.chevalleyRing k :=
  fun h => hx (h (SemidirectProduct.inr p))

/-- `W ⋊ π_0(κ)` acting trivially: `c̄ = ρ_κ × t`, every function is invariant.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem chevalleyRing_eq_top (h : S.act k = 1) : S.chevalleyRing k = ⊤ :=
  eq_top_iff.mpr fun x _ g => show S.act k g x = x by rw [h]; rfl

/-- `W_H ⋊ π_0(κ)` acting trivially through `j`: `k[c̄_H] = A`, whatever `W ⋊ π_0(κ)` does.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem endoscopicChevalleyRing_eq_top (h : (S.act k).comp S.j = 1) :
    S.endoscopicChevalleyRing k = ⊤ :=
  eq_top_iff.mpr fun x _ g => show S.act k (S.j g) x = x by rw [← MonoidHom.comp_apply, h]; rfl

/-- `π_0(κ)` translates the fibre of `ρ_κ` and acts on `t` through `μ ∘ o_G(κ)`:
`(a f)(p) = μ(o_G(κ) a) f(p a)`. Catches an action of `π_0(κ)` untied from `ρ_κ` or from `Out(G)`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem act_inr_apply (a : ComponentGroup O E.κ) (f : E.coordRing k X) (p : E.ρκ.P) :
    S.act k (SemidirectProduct.inr a) f p =
      P.symAction k (μ (ComponentGroup.toOut O E.κ a)) (f (((1 : Γ), op a) • p)) := by
  rw [act_apply, SemidirectProduct.left_inr, SemidirectProduct.right_inr, OneMemClass.coe_one,
    one_mul]

/-- `W` permutes the root forms `dα` on `ρ_κ × t`: `w · t(dα) = t(d(wα))`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem act_inl_t_root (w : P.weylGroup) (i : ι) :
    S.act k (SemidirectProduct.inl w) (E.t k X (SymmetricAlgebra.ι k _ ((1 : k) ⊗ₜ[ℤ] P.root i))) =
      E.t k X (SymmetricAlgebra.ι k _ ((1 : k) ⊗ₜ[ℤ] P.root ((w : P.Aut) • i))) :=
    funext fun _ => by
  rw [act_apply, SemidirectProduct.right_inl, map_one, map_one, mul_one]
  exact symAction_root _ i

/-- `π_0(κ)` moves the root forms through `μ ∘ o_G(κ)`: `a · t(dα) = t(d(μ(o_G(κ) a) α))`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem act_inr_t_root (a : ComponentGroup O E.κ) (i : ι) :
    S.act k (SemidirectProduct.inr a) (E.t k X (SymmetricAlgebra.ι k _ ((1 : k) ⊗ₜ[ℤ] P.root i))) =
      E.t k X (SymmetricAlgebra.ι k _
        ((1 : k) ⊗ₜ[ℤ] P.root (μ (ComponentGroup.toOut O E.κ a) • i))) := funext fun p => by
  rw [act_inr_apply]
  exact symAction_root _ i

/-- A function on `c̄` is, at each point of the fibre of `ρ_κ`, a `W`-invariant function on `t`
(a function on `c = t//W`).
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem symAction_apply_of_mem_chevalleyRing {f : E.coordRing k X} (hf : f ∈ S.chevalleyRing k)
    (w : P.weylGroup) (p : E.ρκ.P) : P.symAction k w (f p) = f p := by
  have h := congrFun (hf (SemidirectProduct.inl w)) p
  change S.act k (SemidirectProduct.inl w) f p = f p at h
  rwa [act_apply, SemidirectProduct.right_inl, SemidirectProduct.left_inl, map_one, map_one,
    mul_one, op_one, show (((1 : Γ), (1 : (ComponentGroup O E.κ)ᵐᵒᵖ)) : Γ × _) = 1 from rfl,
    one_smul] at h

/-- `t(D_G) ∈ k[c̄]`: `W ⋊ π_0(κ)` acts on `t` through `Aut(Φ)`, which permutes `Φ`.
Catalogue: nt-con-transfer-of-stable-conjugacy-classes-endoscopic-transfer-map. -/
theorem t_rootProduct_univ_mem [Fintype ι] :
    E.t k X (P.rootProduct k Finset.univ) ∈ S.chevalleyRing k := fun _ => funext fun _ =>
  symAction_rootProduct _ _ fun _ => by simp only [Finset.mem_univ]

/-- `t(D_G)` is `W`-invariant (`W` permutes the roots).
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem act_inl_t_discriminant [Fintype ι] (w : P.weylGroup) :
    S.act k (SemidirectProduct.inl w) (E.t k X (P.discriminant k)) = E.t k X (P.discriminant k) :=
  t_rootProduct_univ_mem S (SemidirectProduct.inl w)

/-- `t(D_G) ∈ k[c̄]`: `D_G` is invariant under `W ⋊ π_0(κ)`, so `D̄_G` is cut out by a function
on `c̄`.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
theorem t_discriminant_mem_chevalleyRing [Fintype ι] :
    E.t k X (P.discriminant k) ∈ S.chevalleyRing k :=
  t_rootProduct_univ_mem S

/-- `j (w, a) = (w w_a, a)`: the `W`-component of `j`. -/
theorem j_left (g : S.weylGroupH ⋊[S.ψH] ComponentGroup O E.κ) :
    (S.j g).left = (g.left : P.weylGroup) * (S.s g.right).left := by
  show (SemidirectProduct.inl (g.left : P.weylGroup) * S.s g.right).left = _
  rw [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one,
    MulAut.one_apply]

/-- `j (w, a) = (w w_a, a)`: the `π_0(κ)`-component of `j`. -/
theorem j_right (g : S.weylGroupH ⋊[S.ψH] ComponentGroup O E.κ) : (S.j g).right = g.right := by
  show (SemidirectProduct.inl (g.left : P.weylGroup) * S.s g.right).right = _
  rw [SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, S.right_s]

/-- `W_H` stabilises `Φ_H` (it is generated by reflections in `Φ_H`). -/
theorem weylGroupH_le_stabilizer :
    S.weylGroupH ≤ (MulAction.stabilizer P.Aut (S.ΦH : Set ι)).comap P.weylGroup.subtype := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  exact (MulAction.mem_stabilizer_set' S.ΦH.finite_toSet).mpr fun j hj =>
    reflectionPerm_mem S i j hi hj

/-- `W_H ⋊ π_0(κ)` stabilises `Φ_H` (acting through `j`, `W_H` by reflections in `Φ_H`,
`π_0(κ)` through the lift `s`, by `w_a · μ(o_G(κ) a)`). -/
theorem smul_mem_ΦH_iff (g : S.weylGroupH ⋊[S.ψH] ComponentGroup O E.κ) (i : ι) :
    ((((S.j g).left : P.weylGroup) : P.Aut) * μ (ComponentGroup.toOut O E.κ (S.j g).right)) • i ∈
      S.ΦH ↔ i ∈ S.ΦH := by
  have hW := weylGroupH_le_stabilizer S
  have hμ : ((S.s g.right).left : P.Aut) * μ (ComponentGroup.toOut O E.κ g.right) ∈
      MulAction.stabilizer P.Aut (S.ΦH : Set ι) :=
    (MulAction.mem_stabilizer_set' S.ΦH.finite_toSet).mpr fun j hj => smul_mem S _ j hj
  have hw : ((g.left : P.weylGroup) : P.Aut) ∈ MulAction.stabilizer P.Aut (S.ΦH : Set ι) :=
    hW g.left.2
  rw [j_left, j_right, Subgroup.coe_mul, mul_assoc]
  exact MulAction.mem_stabilizer_set.mp (mul_mem hw hμ) i

/-- `t(D_H) ∈ k[c̄_H]`: `D_H` is invariant under `W_H ⋊ π_0(κ)` (`Φ_H` a root subsystem stable
under `w_a · μ(o_G(κ) a)`, `s a = (w_a, a)`), so `D̄_H` is cut out by a function on `c̄_H`.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
theorem t_rootProduct_ΦH_mem_endoscopicChevalleyRing :
    E.t k X (P.rootProduct k S.ΦH) ∈ S.endoscopicChevalleyRing k := fun g => funext fun _ =>
  symAction_rootProduct _ _ (smul_mem_ΦH_iff S g)

omit [Module.Finite ℤ X] in
/-- An invariant `d` lies in the divisor it cuts out; catches a non-reduced divisor (cut out by
`d²`) or one cut out by the wrong element.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
theorem mem_divisorIdeal_self (R : Subalgebra k (E.coordRing k X)) (d : E.coordRing k X)
    (hd : d ∈ R) : (⟨d, hd⟩ : R) ∈ R.divisorIdeal d :=
  Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self d)

/-- `ν^*` is injective (`ν` is dominant).
Catalogue: nt-con-transfer-of-stable-conjugacy-classes-endoscopic-transfer-map. -/
theorem transfer_injective : Function.Injective (S.transfer k) :=
  Subalgebra.inclusion_injective _

/-- `ν^*` is the identity on functions on `ρ_κ × t`.
Catalogue: nt-con-transfer-of-stable-conjugacy-classes-endoscopic-transfer-map. -/
theorem coe_transfer (x : S.chevalleyRing k) : (S.transfer k x : E.coordRing k X) = x := rfl

/-- `ν^{rs}` restricts `ν`: it agrees with `ν^*` on `k[c̄] → k[c̄]_{D_G}`.
Catalogue: nt-con-transfer-of-stable-conjugacy-classes-endoscopic-transfer-map. -/
theorem transferRS_algebraMap [Fintype ι] (x : S.chevalleyRing k) :
    S.transferRS k (algebraMap _ _ x) = algebraMap _ _ (S.transfer k x) := by
  simp [ChevalleyPresentation.transferRS, IsLocalization.Away.map, IsLocalization.map_eq]

omit [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] in
/-- `∏_{α ∈ Φ} dα` is the discriminant `D_G` of `RootPairing.discriminant`.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
theorem rootProduct_univ [Fintype ι] : P.rootProduct k Finset.univ = P.discriminant k := rfl

/-- `G` a torus (no roots): `D̄_G` is empty (the unit ideal), `c̄^{rs} = c̄`.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
theorem twistedDiscriminant_of_isEmpty [Fintype ι] [IsEmpty ι] :
    S.twistedDiscriminant k = ⊤ := by
  simp [ChevalleyPresentation.twistedDiscriminant, ChevalleyPresentation.discriminant,
    Subalgebra.divisorIdeal, RootPairing.rootProduct, Finset.univ_eq_empty]

/-- If `t` kills some `dα` (a point on a root hyperplane), `D̄_G` contains everything there:
the ideal is `⊥`.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
theorem twistedDiscriminant_eq_bot [Fintype ι] (i : ι)
    (hi : E.t k X (SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root i)) = 0) :
    S.twistedDiscriminant k = ⊥ := by
  rw [ChevalleyPresentation.twistedDiscriminant, show (S.discriminant k : E.coordRing k X) =
    E.t k X (P.rootProduct k Finset.univ) from rfl, Subalgebra.divisorIdeal,
    RootPairing.rootProduct, map_prod,
    Finset.prod_eq_zero (Finset.mem_univ i) hi,
    Ideal.span_singleton_eq_bot.mpr rfl]
  exact Ideal.comap_bot_of_injective _ Subtype.val_injective

/-- `H` a torus (`Φ_H = ∅`): `D̄_H` is empty.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
theorem endoscopicTwistedDiscriminant_empty (hΦ : S.ΦH = ∅) :
    S.endoscopicTwistedDiscriminant k = ⊤ := by
  simp [ChevalleyPresentation.endoscopicTwistedDiscriminant, Subalgebra.divisorIdeal,
    RootPairing.rootProduct, hΦ]

/-- A root of `H` vanishing under `t` puts the point in `D̄_H`.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
theorem endoscopicTwistedDiscriminant_eq_bot (i : ι) (hiH : i ∈ S.ΦH)
    (hi : E.t k X (SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root i)) = 0) :
    S.endoscopicTwistedDiscriminant k = ⊥ := by
  rw [ChevalleyPresentation.endoscopicTwistedDiscriminant, Subalgebra.divisorIdeal,
    RootPairing.rootProduct, map_prod, Finset.prod_eq_zero hiH hi,
    Ideal.span_singleton_eq_bot.mpr rfl]
  exact Ideal.comap_bot_of_injective _ Subtype.val_injective

/-- `H = G` (`Φ_H = Φ`): `R^G_H = 0` (the unit ideal).
Catalogue: nt-con-the-divisor-r-g-h-measuring-the-discrepancy-between-d-g-and. -/
theorem discrepancyDivisor_univ [Fintype ι] (hΦ : S.ΦH = Finset.univ) (b : P.Base) :
    S.discrepancyDivisor k b = ⊤ := by
  simp [ChevalleyPresentation.discrepancyDivisor, Subalgebra.divisorIdeal,
    RootPairing.rootProduct, hΦ]

/-- A positive root outside `Φ_H` vanishing under `t` puts the point in `R^G_H`.
Catalogue: nt-con-the-divisor-r-g-h-measuring-the-discrepancy-between-d-g-and. -/
theorem discrepancyDivisor_eq_bot [Fintype ι] (b : P.Base) (i : ι) (hpos : b.IsPos i)
    (hiH : i ∉ S.ΦH)
    (hi : E.t k X (SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root i)) = 0) :
    S.discrepancyDivisor k b = ⊥ := by
  classical
  rw [ChevalleyPresentation.discrepancyDivisor, Subalgebra.divisorIdeal,
    RootPairing.rootProduct, map_prod,
    Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hiH⟩) hi,
    Ideal.span_singleton_eq_bot.mpr rfl]
  exact Ideal.comap_bot_of_injective _ Subtype.val_injective

omit [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] in
open scoped Classical in
/-- `D_G = (-1)^{|Φ⁺|} (∏_{α ∈ Φ⁺} dα)²`, as `d_{-α} = -dα`. -/
theorem rootProduct_univ_eq_sq [Fintype ι] (b : P.Base) :
    P.rootProduct k Finset.univ = (-1) ^ (Finset.univ.filter b.IsPos).card *
      P.rootProduct k (Finset.univ.filter b.IsPos) ^ 2 := by
  let := P.indexNeg
  have hneg : ∀ i, SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root (-i)) =
      -SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root i) := fun i => by
    rw [RootPairing.indexNeg_neg, P.root_reflectionPerm, P.reflection_apply_self,
      TensorProduct.tmul_neg, map_neg]
  have hnot : ∏ i ∈ Finset.univ.filter (fun i => ¬ b.IsPos i),
      SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root i) =
      ∏ i ∈ Finset.univ.filter b.IsPos,
        SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root (-i)) := by
    refine Finset.prod_nbij' (fun i => -i) (fun i => -i) ?_ ?_ (fun i _ => neg_neg i)
      (fun i _ => neg_neg i) (fun i _ => by rw [neg_neg])
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (RootPairing.Base.IsPos.neg_iff_not b i).mpr hi
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (RootPairing.Base.IsPos.neg_iff_not b (-i)).mp (by rwa [neg_neg])
  rw [RootPairing.rootProduct, RootPairing.rootProduct,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ b.IsPos, hnot]
  simp_rw [hneg]
  rw [Finset.prod_neg]
  ring

omit [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] in
open scoped Classical in
/-- `D_G = ±(∏_{α ∈ Φ⁺} dα)²`: with `Φ_H = ∅` (so `D_H = 0`), `(t D_G) = (t ∏_{Φ⁺} dα)²` as
ideals of `A`, the untwisted `ν^* D_G = D_H + 2 R^G_H`. Separates `R^G_H` from `2 R^G_H`.
Catalogue: nt-con-the-divisor-r-g-h-measuring-the-discrepancy-between-d-g-and. -/
theorem span_t_discriminant_eq_sq [Fintype ι] (b : P.Base) :
    Ideal.span {E.t k X (P.rootProduct k Finset.univ)} =
      Ideal.span {E.t k X (P.rootProduct k (Finset.univ.filter b.IsPos))} ^ 2 := by
  rw [rootProduct_univ_eq_sq b, map_mul, map_pow, map_pow, map_neg, map_one,
    Ideal.span_singleton_pow, Ideal.span_singleton_mul_left_unit (isUnit_neg_one.pow _)]

open scoped Classical in
/-- With `Φ_H = ∅`, `t D_G` lies in `(R^G_H)²` on `c̄_H` (`ν^* D_G = D_H + 2 R^G_H`, `D_H = 0`).
Catches `R^G_H` cut out over all of `Φ ∖ Φ_H` (that is, `2 R^G_H`).
Catalogue: nt-con-the-divisor-r-g-h-measuring-the-discrepancy-between-d-g-and. -/
theorem mem_discrepancyDivisor_sq [Fintype ι] (hΦ : S.ΦH = ∅) (b : P.Base)
    (hR : E.t k X (P.rootProduct k (Finset.univ.filter b.IsPos)) ∈ S.endoscopicChevalleyRing k)
    (hD : E.t k X (P.rootProduct k Finset.univ) ∈ S.endoscopicChevalleyRing k) :
    (⟨_, hD⟩ : S.endoscopicChevalleyRing k) ∈ S.discrepancyDivisor k b ^ 2 := by
  have hmem : (⟨_, hR⟩ : S.endoscopicChevalleyRing k) ∈ S.discrepancyDivisor k b := by
    have hfin : (Finset.univ.filter fun i => b.IsPos i ∧ i ∉ S.ΦH) =
        Finset.univ.filter b.IsPos := by
      ext i
      simp [hΦ]
    unfold ChevalleyPresentation.discrepancyDivisor
    convert mem_divisorIdeal_self _ _ hR using 4
  have he : (⟨_, hD⟩ : S.endoscopicChevalleyRing k) =
      (-1) ^ (Finset.univ.filter b.IsPos).card * ⟨_, hR⟩ ^ 2 :=
    Subtype.ext (by simp [rootProduct_univ_eq_sq b])
  rw [he, pow_two (S.discrepancyDivisor k b), pow_two]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hmem hmem)

/-- `j : W_H ⋊ π_0(κ) → W ⋊ π_0(κ)` is injective (Lemme 1.9.1). Catches a `j` that collapses
`W_H` or `π_0(κ)`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem j_injective : Function.Injective S.j := fun g h hgh => by
  have hr : g.right = h.right := by rw [← j_right S g, ← j_right S h, hgh]
  have hl := congrArg SemidirectProduct.left hgh
  rw [j_left, j_left, hr, mul_left_inj] at hl
  exact SemidirectProduct.ext (Subtype.ext hl) hr

/-- The image of `j` is `{(w, a) | w ∈ W_H · w_a}`, `s a = (w_a, a)`: `j` lies over the identity
on `π_0(κ)` and over each `a` is the coset `W_H · w_a`, no more.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem range_j :
    Set.range S.j = {g | g.left ∈ (S.weylGroupH : Set P.weylGroup) * {(S.s g.right).left}} := by
  ext g
  constructor
  · rintro ⟨h, rfl⟩
    rw [Set.mem_ofPred_eq, j_left, j_right]
    exact Set.mul_mem_mul h.left.2 rfl
  · rintro ⟨w, hw, _, rfl, hg⟩
    refine ⟨⟨⟨w, hw⟩, g.right⟩, SemidirectProduct.ext ?_ ?_⟩
    · rw [j_left]
      exact hg
    · rw [j_right]

variable (k P) in
/-- `W` acting on `k[t] = Sym(t^*)` by the Weyl action. -/
noncomputable abbrev weylSym :
    P.weylGroup →* (SymmetricAlgebra k (k ⊗[ℤ] X) ≃ₐ[k] SymmetricAlgebra k (k ⊗[ℤ] X)) :=
  (AlgEquiv.algHomUnitsEquiv k _).toMonoidHom.comp
    ((MonoidHom.toHomUnits (P.symAction k)).comp P.weylGroup.subtype)

omit [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] in
/-- `symAction (g⁻¹)` undoes `symAction g`. -/
theorem symAction_inv_apply (g : P.Aut) (x : SymmetricAlgebra k (k ⊗[ℤ] X)) :
    P.symAction k g⁻¹ (P.symAction k g x) = x := by
  rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgHom.one_apply]

/-- `(w, 1) σ a` acts on `A` by `f ↦ (p ↦ (w · w_a · μ(o_G(κ) a)) f(p a))`, for a lift
`σ a = (w_a, a)`. -/
theorem act_inl_mul_apply (σ : ComponentGroup O E.κ →* P.weylGroup ⋊[S.ψ] ComponentGroup O E.κ)
    (hσ : ∀ a, (σ a).right = a) (w : P.weylGroup) (a : ComponentGroup O E.κ)
    (f : E.coordRing k X) (p : E.ρκ.P) :
    S.act k (SemidirectProduct.inl w * σ a) f p = P.symAction k ((w : P.Aut) *
      (((σ a).left : P.Aut) * μ (ComponentGroup.toOut O E.κ a))) (f (((1 : Γ), op a) • p)) := by
  rw [act_apply, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply, one_mul,
    hσ, Subgroup.coe_mul, mul_assoc]

/-- Evaluation at a point `p₀` of the fibre of `ρ_κ` identifies the functions on `ρ_κ × t`
invariant under `K ⋊ π_0(κ)`, acting through `(w, a) ↦ (w, 1) σ a` for a lift `σ a = (w_a, a)`,
with the `K`-invariant functions on `t`, for `K ≤ W` stable under conjugation by `σ a`. -/
theorem nonempty_algEquiv_eval
    (σ : ComponentGroup O E.κ →* P.weylGroup ⋊[S.ψ] ComponentGroup O E.κ)
    (hσ : ∀ a, (σ a).right = a) (K : Subgroup P.weylGroup)
    (hK : ∀ a w, w ∈ K → (σ a).left * S.ψ a w * (σ a).left⁻¹ ∈ K)
    (R₁ : Subalgebra k (E.coordRing k X))
    (hR₁ : ∀ f, f ∈ R₁ ↔ ∀ w ∈ K, ∀ a, S.act k (SemidirectProduct.inl w * σ a) f = f)
    (R₂ : Subalgebra k (SymmetricAlgebra k (k ⊗[ℤ] X)))
    (hR₂ : ∀ φ, φ ∈ R₂ ↔ ∀ w ∈ K, P.symAction k w φ = φ) : Nonempty (R₁ ≃ₐ[k] R₂) := by
  obtain ⟨p₀⟩ := E.ρκ.nonempty
  let e := Equiv.ofBijective _ (E.ρκ.bijective p₀)
  let m : ComponentGroup O E.κ → P.Aut := fun a =>
    ((σ a).left : P.Aut) * μ (ComponentGroup.toOut O E.κ a)
  have hm : ∀ a b, m (a * b) = m a * m b := fun a b => by
    simp only [m, map_mul σ, SemidirectProduct.mul_left, Subgroup.coe_mul, hσ, S.coe_ψ, map_mul]
    group
  have hm1 : m 1 = 1 := by
    simp only [m, map_one, SemidirectProduct.one_left, OneMemClass.coe_one, mul_one]
  have hact : ∀ (w : P.weylGroup) a (f : E.coordRing k X) p,
      S.act k (SemidirectProduct.inl w * σ a) f p =
        P.symAction k ((w : P.Aut) * m a) (f (((1 : Γ), op a) • p)) :=
    act_inl_mul_apply S σ hσ
  have htr : ∀ f ∈ R₁, ∀ (a : ComponentGroup O E.κ) (p : E.ρκ.P),
      f (((1 : Γ), op a) • p) = P.symAction k (m a)⁻¹ (f p) := fun f hf a p => by
    have h := congrFun ((hR₁ f).1 hf 1 K.one_mem a) p
    rw [hact, OneMemClass.coe_one, one_mul] at h
    rw [← h, symAction_inv_apply]
  have hfp : ∀ p, p = ((1 : Γ), op (e.symm p)) • p₀ := fun p => (e.apply_symm_apply p).symm
  have he1 : e.symm p₀ = 1 := e.symm_apply_eq.mpr (one_smul _ p₀).symm
  let F : R₁ →ₐ[k] R₂ := AlgHom.codRestrict ((Pi.evalAlgHom k _ p₀).comp R₁.val) R₂
    fun f => (hR₂ _).2 fun w hw => by
      have h := congrFun ((hR₁ f).1 f.2 w hw 1) p₀
      rw [hact, hm1, mul_one, op_one, show (((1 : Γ), (1 : (ComponentGroup O E.κ)ᵐᵒᵖ)) : Γ × _) = 1
        from rfl, one_smul] at h
      exact h
  refine ⟨AlgEquiv.ofBijective F ⟨fun f g hfg => Subtype.ext (funext fun p => ?_), fun φ => ?_⟩⟩
  · have h0 : f.1 p₀ = g.1 p₀ := congrArg Subtype.val hfg
    rw [hfp p, htr _ f.2, htr _ g.2, h0]
  · let f : E.coordRing k X := fun p => P.symAction k (m (e.symm p))⁻¹ φ
    have hf : f ∈ R₁ := (hR₁ f).2 fun w hw a => funext fun p => by
      rw [hact]
      have hpa : e.symm (((1 : Γ), op a) • p) = e.symm p * a := by
        rw [e.symm_apply_eq]
        conv_lhs => rw [hfp p]
        rw [smul_smul, Prod.mk_mul_mk, one_mul, ← op_mul]
        rfl
      have hw' : (w : P.Aut) * (m (e.symm p))⁻¹ = (m (e.symm p))⁻¹ *
          (((σ (e.symm p)).left * S.ψ (e.symm p) w * (σ (e.symm p)).left⁻¹ : P.weylGroup) :
            P.Aut) := by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, S.coe_ψ]
        simp only [m, InvMemClass.coe_inv]
        group
      simp only [f]
      rw [hpa, hm, ← AlgHom.mul_apply, ← map_mul, mul_inv_rev, ← mul_assoc, mul_assoc _ (m a),
        mul_inv_cancel, mul_one, hw', map_mul, AlgHom.mul_apply,
        (hR₂ φ).1 φ.2 _ (hK _ _ hw)]
    refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
    show P.symAction k (m (e.symm p₀))⁻¹ φ = φ
    rw [he1, hm1, inv_one, map_one, AlgHom.one_apply]

/-- `k[c̄] = A^{W ⋊ π_0(κ)} ≅ k[t]^W` (evaluation at a point of the fibre of `ρ_κ`): `c̄` is the
twist of `c = t//W` by `ρ_κ`. Catches a `k[c̄]` taken under too small or too large a group, or
an action of `π_0(κ)` that does not translate the fibre.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem nonempty_algEquiv_chevalleyRing :
    letI := MulSemiringAction.compHom (SymmetricAlgebra k (k ⊗[ℤ] X)) (weylSym k P)
    haveI : SMulCommClass P.weylGroup k (SymmetricAlgebra k (k ⊗[ℤ] X)) :=
      ⟨fun g r a => map_smul (weylSym k P g) r a⟩
    Nonempty (S.chevalleyRing k ≃ₐ[k]
      FixedPoints.subalgebra k (SymmetricAlgebra k (k ⊗[ℤ] X)) P.weylGroup) := by
  refine nonempty_algEquiv_eval S SemidirectProduct.inr SemidirectProduct.right_inr ⊤
    (fun _ _ _ => Subgroup.mem_top _) _ (fun f => ?_) _ (fun φ => ?_)
  · refine ⟨fun h w _ a => h _, fun h g => ?_⟩
    have := h g.left (Subgroup.mem_top _) g.right
    rwa [SemidirectProduct.inl_left_mul_inr_right] at this
  · exact ⟨fun h w _ => h w, fun h w => h w (Subgroup.mem_top _)⟩

/-- `k[c̄_H] = A^{W_H ⋊ π_0(κ)} ≅ k[t]^{W_H}` (evaluation at a point of the fibre of `ρ_κ`;
`π_0(κ)` acting through the lift `s`). Catches a `k[c̄_H]` not taken through `j`, or under `W`
instead of `W_H`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem nonempty_algEquiv_endoscopicChevalleyRing :
    letI := MulSemiringAction.compHom (SymmetricAlgebra k (k ⊗[ℤ] X))
      ((weylSym k P).comp S.weylGroupH.subtype)
    haveI : SMulCommClass S.weylGroupH k (SymmetricAlgebra k (k ⊗[ℤ] X)) :=
      ⟨fun g r a => map_smul (weylSym k P g) r a⟩
    Nonempty (S.endoscopicChevalleyRing k ≃ₐ[k]
      FixedPoints.subalgebra k (SymmetricAlgebra k (k ⊗[ℤ] X)) S.weylGroupH) := by
  refine nonempty_algEquiv_eval S S.s S.right_s S.weylGroupH
    (fun a w hw => S.coe_ψH a ⟨w, hw⟩ ▸ (S.ψH a ⟨w, hw⟩).2) _ (fun f => ?_) _ (fun φ => ?_)
  · exact ⟨fun h w hw a => h ⟨⟨w, hw⟩, a⟩, fun h g => h g.left.1 g.left.2 g.right⟩
  · exact ⟨fun h w hw => h ⟨w, hw⟩, fun h w => h w.1 w.2⟩

end Invariants

/-- `H = G`: `r_G^G(D) = 0`.
Catalogue: nt-not-endoscopic-discrepancy-invariant-r-h-g-d. -/
theorem discrepancyInvariant_univ {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) (degD : ℤ) : discrepancyInvariant P Finset.univ degD = 0 := by
  simp [discrepancyInvariant, Nat.card_range_of_injective P.root.injective]

/-- `H` a torus, `deg D = 6`: `r = |Φ| · 6 / 2 = 3 |Φ|` (for `SL_2`: `6`).
Catalogue: nt-not-endoscopic-discrepancy-invariant-r-h-g-d. -/
theorem discrepancyInvariant_torus {ι X Y : Type*} [Fintype ι] [AddCommGroup X]
    [AddCommGroup Y] (P : RootPairing ι ℤ X Y) :
    discrepancyInvariant P ∅ 6 = 3 * Fintype.card ι := by
  simp [discrepancyInvariant, Nat.card_range_of_injective P.root.injective]
  ring

/-- `α ↦ -α` on the index set of a root pairing. -/
theorem reflectionPerm_self_involutive {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) : Function.Involutive fun i => P.reflectionPerm i i := fun i =>
  P.root.injective (by
    rw [P.root_reflectionPerm, P.reflection_apply_self, P.root_reflectionPerm,
      P.reflection_apply_self, neg_neg])

/-- `-1 ∈ Aut(Φ)`, acting by `-1` on `X` and on `Y`. -/
def negAut {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y) :
    P.Aut where
  weightMap := -LinearMap.id
  coweightMap := -LinearMap.id
  indexEquiv := Function.Involutive.toPerm _ (reflectionPerm_self_involutive P)
  weight_coweight_transpose := by ext; simp
  root_weightMap := funext fun i => by
    simp [P.root_reflectionPerm, P.reflection_apply_self]
  coroot_coweightMap := funext fun i => by
    simp [P.coroot_reflectionPerm, P.coreflection_apply_self]
  bijective_weightMap := by
    simp only [LinearMap.coe_neg, LinearMap.id_coe]
    exact neg_bijective
  bijective_coweightMap := by
    simp only [LinearMap.coe_neg, LinearMap.id_coe]
    exact neg_bijective

/-- `-1` is central in `Aut(Φ)`. -/
theorem negAut_mul_comm {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) (g : P.Aut) : negAut P * g = g * negAut P := by
  refine RootPairing.Equiv.ext ?_ ?_ ?_
  · exact LinearMap.ext fun x => (map_neg g.toHom.weightMap x).symm
  · exact LinearMap.ext fun y => map_neg g.toHom.coweightMap y
  · exact _root_.Equiv.ext fun i => P.root.injective (by
      show P.root (P.reflectionPerm (g.indexEquiv i) (g.indexEquiv i)) =
        P.root (g.indexEquiv (P.reflectionPerm i i))
      rw [P.root_reflectionPerm, P.reflection_apply_self,
        RootPairing.Equiv.root_indexEquiv_eq_smul, RootPairing.Equiv.root_indexEquiv_eq_smul,
        P.root_reflectionPerm, P.reflection_apply_self, smul_neg])

/-- `(-1)² = 1` in `Aut(Φ)`. -/
theorem negAut_mul_self {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) : negAut P * negAut P = 1 := by
  refine RootPairing.Equiv.ext ?_ ?_ ?_
  · exact LinearMap.ext fun x => neg_neg x
  · exact LinearMap.ext fun y => neg_neg y
  · exact _root_.Equiv.ext fun i => reflectionPerm_self_involutive P i

noncomputable section GL3

open Matrix ComplementaryLemmas.GLThreePoints HopfAlgebra.GLThree RootPairingExamples

/-- `ᵗg⁻¹` on `GL_3(ℂ)`. -/
def invTrFun3 (g : GL (Fin 3) ℂ) : GL (Fin 3) ℂ :=
  ⟨(↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℂ)ᵀ, (↑g : Matrix (Fin 3) (Fin 3) ℂ)ᵀ,
    by rw [← transpose_mul, g.mul_inv, transpose_one],
    by rw [← transpose_mul, g.inv_mul, transpose_one]⟩

/-- `g ↦ ᵗg⁻¹` is an involution. -/
theorem invTrFun3_invTrFun3 (g : GL (Fin 3) ℂ) : invTrFun3 (invTrFun3 g) = g :=
  Units.ext (transpose_transpose _)

/-- `g ↦ ᵗg⁻¹` is continuous. -/
theorem continuous_invTrFun3 : Continuous invTrFun3 :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose,
    Units.continuous_val.matrix_transpose⟩

/-- `g ↦ ᵗg⁻¹` as an automorphism of `GL_3(ℂ)`. -/
def invTr3 : MulAut (GL (Fin 3) ℂ) where
  toFun := invTrFun3
  invFun := invTrFun3
  left_inv := invTrFun3_invTrFun3
  right_inv := invTrFun3_invTrFun3
  map_mul' g h := Units.ext <| by
    simp [invTrFun3, _root_.mul_inv_rev, transpose_mul]

/-- `(g ↦ ᵗg⁻¹)² = 1`. -/
theorem invTr3_mul_self : invTr3 * invTr3 = 1 := MulEquiv.ext invTrFun3_invTrFun3

/-- `Out(GL₃) = ℤˣ = {±1}`. -/
def OutGL3 : Type := ℤˣ

/-- The group structure of `OutGL3`. -/
instance : CommGroup OutGL3 := inferInstanceAs (CommGroup ℤˣ)

/-- Decidable equality on `OutGL3`. -/
instance : DecidableEq OutGL3 := inferInstanceAs (DecidableEq ℤˣ)

/-- `Γ = Out(GL₃)` is discrete. -/
instance : TopologicalSpace OutGL3 := ⊥

/-- `Γ = Out(GL₃)` is discrete. -/
instance : DiscreteTopology OutGL3 := ⟨rfl⟩

/-- `Out(GL₃) → Aut(GL_3(ℂ))`: `-1 ↦ (g ↦ ᵗg⁻¹)`. -/
def outHom3 : OutGL3 →* MulAut (GL (Fin 3) ℂ) where
  toFun u := if (u : ℤˣ) = 1 then 1 else invTr3
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp (config := { decide := true }) [invTr3_mul_self] <;> rfl

/-- `Out(GL₃)` acts on `GL_3(ℂ)` through `outHom3`. -/
instance : MulDistribMulAction OutGL3 (GL (Fin 3) ℂ) := MulDistribMulAction.compHom _ outHom3

/-- The action of `Out(GL₃)` unfolded. -/
theorem smul3_def (u : OutGL3) (g : GL (Fin 3) ℂ) : u • g = outHom3 u g := rfl

/-- `Out(GL₃)` acts continuously. -/
instance : ContinuousConstSMul OutGL3 (GL (Fin 3) ℂ) where
  continuous_const_smul u := by
    simp only [smul3_def, outHom3, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs
    · exact continuous_id
    · exact continuous_invTrFun3

/-- `κ = diag(1, 1, -1)`. -/
def kappa3 : GL (Fin 3) ℂ :=
  Units.map (diagonalRingHom (Fin 3) ℂ).toMonoidHom (MulEquiv.piUnits.symm ![1, 1, -1])

/-- The matrix of `κ`. -/
theorem coe_kappa3 : (kappa3 : Matrix (Fin 3) (Fin 3) ℂ) = diagonal ![1, 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappa3]

/-- `κ² = 1`. -/
theorem kappa3_mul_self : kappa3 * kappa3 = 1 := Units.ext <| by
  rw [Units.val_mul, coe_kappa3, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `ᵗκ⁻¹ = κ`. -/
theorem invTr3_kappa3 : invTr3 kappa3 = kappa3 := Units.ext <| by
  show (↑kappa3⁻¹ : Matrix (Fin 3) (Fin 3) ℂ)ᵀ = kappa3
  rw [inv_eq_of_mul_eq_one_left kappa3_mul_self, coe_kappa3, diagonal_transpose]

/-- `Out(GL₃)` fixes `κ`. -/
theorem smul_kappa3 (u : OutGL3) : u • kappa3 = kappa3 := by
  rw [smul3_def]
  simp only [outHom3, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs
  · rfl
  · exact invTr3_kappa3

/-- `κ = diag(1, 1, -1) ≠ 1`. -/
theorem kappa3_ne_one : kappa3 ≠ 1 := fun h => by
  have h22 := congrArg (fun g : GL (Fin 3) ℂ => (g : Matrix (Fin 3) (Fin 3) ℂ) 2 2) h
  simp only [coe_kappa3] at h22
  change (-1 : ℂ) = 1 at h22
  norm_num at h22

/-- `(1, σ) ∈ (Ĝ ⋊ Out(G))_κ`, as `ᵗκ⁻¹ = κ`. -/
theorem inr_mem_twistedCentralizer_kappa3 (σ : OutGL3) :
    SemidirectProduct.inr σ ∈ twistedCentralizer OutGL3 kappa3 := by
  rw [twistedCentralizer, Subgroup.mem_centralizer_singleton_iff]
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.left_inl, SemidirectProduct.right_inr, SemidirectProduct.right_inl,
      MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply, one_mul,
      mul_one, smul_one, smul_kappa3]
  · simp

/-- `σ ↦` the class of `(1, σ)` in `π_0(κ)`. -/
def clsGL3 : OutGL3 →* ComponentGroup OutGL3 kappa3 :=
  (QuotientGroup.mk' _).comp
    ((SemidirectProduct.inr).codRestrict _ inr_mem_twistedCentralizer_kappa3)

/-- `o_G(κ)` sends `[(1, σ)]` to `σ`. -/
theorem toOut_clsGL3 (σ : OutGL3) : ComponentGroup.toOut OutGL3 kappa3 (clsGL3 σ) = σ := rfl

/-- `Ĥ = GL₂ × GL₁`: the centraliser of `κ = diag(1, 1, -1)` in `GL₃(ℂ)` is connected.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
theorem endoscopicDual_kappa3 : endoscopicDual kappa3 = Subgroup.centralizer {kappa3} := by
  have := isPreconnected_iff_preconnectedSpace.1
    (ComplementaryLemmas.LinearCentralizer.isPreconnected_centralizer kappa3)
  refine le_antisymm (fun x hx => ?_) fun x hx => Subgroup.mem_map.2 ⟨⟨x, hx⟩, ?_, rfl⟩
  · obtain ⟨y, -, rfl⟩ := Subgroup.mem_map.1 hx
    exact y.2
  · exact (PreconnectedSpace.connectedComponent_eq_univ (1 : Subgroup.centralizer {kappa3})).ge
      (Set.mem_univ _)

/-- `π_0(κ) = Out(GL₃)`: each component of `(Ĝ ⋊ Out(G))_κ` contains one `(1, σ)`.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
theorem clsGL3_toOut (a : ComponentGroup OutGL3 kappa3) :
    clsGL3 (ComponentGroup.toOut OutGL3 kappa3 a) = a := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  let y : twistedCentralizer OutGL3 kappa3 :=
    ⟨SemidirectProduct.inr x.1.right, inr_mem_twistedCentralizer_kappa3 _⟩
  refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2
    ⟨(y⁻¹ * x).1.left, ?_, SemidirectProduct.ext rfl ?_⟩))
  · rw [endoscopicDual_kappa3, Subgroup.mem_centralizer_singleton_iff]
    have h := congrArg SemidirectProduct.left (Subgroup.mem_centralizer_singleton_iff.1 (y⁻¹ * x).2)
    have hr : (y⁻¹ * x).1.right = 1 := inv_mul_cancel x.1.right
    rwa [SemidirectProduct.mul_left, SemidirectProduct.mul_left, hr, map_one,
      SemidirectProduct.right_inl, map_one] at h
  · exact (inv_mul_cancel x.1.right).symm

/-- The endoscopic datum `κ = diag(1, 1, -1)` of `Ĝ = GL₃(ℂ)`, `T̂` the diagonal torus, over the
quasi-split unitary form (`ρ_G = id` on `Γ = Out(GL₃)`), `ρ_κ` the torsor of `σ ↦ [(1, σ)]`. -/
abbrev gl3DatumTorsor : EndoscopicDatum OutGL3 diagonalTorus (homTorsor (MonoidHom.id OutGL3)) where
  κ := kappa3
  mem_torus := ⟨_, rfl⟩
  ρκ := homTorsor clsGL3
  toHom := ⟨ComponentGroup.toOut OutGL3 kappa3,
    fun x (p : ComponentGroup OutGL3 kappa3) => show
    ComponentGroup.toOut OutGL3 kappa3 (clsGL3 x.1 * p * unop x.2) =
      x.1 * ComponentGroup.toOut OutGL3 kappa3 p * ComponentGroup.toOut OutGL3 kappa3 (unop x.2) by
    rw [map_mul, map_mul]; rfl⟩

/-- The root datum of `GL₃`, written as the dual of that of its dual group `GL₃`. Its roots
`e₁ - e₂, e₂ - e₃, e₁ - e₃` have the indices `0, 1, 2`, and their negatives `3, 4, 5`. -/
abbrev gl3Datum : RootPairing (Fin 6) ℤ XG XG := gl3.flip

/-- `GL₃(ℂ)` is the dual group of `GL₃`, with the diagonal torus.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
def gl3Dual : ComplementaryLemmas.DualGroup diagonalTorus gl3Datum where
  Hopf := HopfAlgebra.GLThree.GL3 ℂ
  split := gl3Split
  rootDatum_eq := rfl
  points := equiv
  isInducing_points := isInducing_equiv
  mem_torus := mem_diagonalTorus_iff

/-- The element of `T̂` with coordinates `t` is a diagonal matrix. -/
theorem coe_torusPoint (t : Multiplicative XG →* ℂ) :
    (gl3Dual.torusPoint t : Matrix (Fin 3) (Fin 3) ℂ) =
      diagonal fun a => t (.ofAdd (e a)) :=
  (equiv_eq_torusPoint_iff _ t).1 (equiv.apply_symm_apply _)

/-- `Φ_H = {±(e₁ - e₂)}`, the roots of `Ĥ = Z_{GL₃}(diag(1, 1, -1)) = GL₂ × GL₁`. -/
def gl3PhiH : Finset (Fin 6) := {0, 3}

/-- `±(e₁ - e₂)` are the roots with trivial coroot at `κ = diag(1, 1, -1)`. -/
theorem mem_gl3PhiH_iff (t : Multiplicative XG →* ℂ) (ht : gl3Dual.torusPoint t = kappa3)
    (i : Fin 6) : i ∈ gl3PhiH ↔ t (.ofAdd (gl3Datum.coroot i)) = 1 := by
  have h : (fun a => t (.ofAdd (e a))) = ![1, 1, -1] :=
    diagonal_injective ((coe_torusPoint t).symm.trans ((congrArg Units.val ht).trans coe_kappa3))
  rw [show gl3Datum.coroot i = gl3.root i from rfl, apply_root, congrFun h, congrFun h]
  fin_cases i <;> simp [gl3PhiH, pos] <;> norm_num

/-- `-1 ∈ Out(GL₃)`. -/
def negOne3 : OutGL3 := (-1 : ℤˣ)

/-- `-1 ≠ 1` in `ℤˣ`. -/
theorem neg_one_ne_one3 : (-1 : ℤˣ) ≠ 1 := by decide

/-- `ℤˣ` acting on the root datum of `GL₃`: `-1 ↦ -1`. -/
def μZ : ℤˣ →* gl3Datum.Aut where
  toFun u := if u = 1 then 1 else negAut gl3Datum
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp only [mul_one, one_mul, mul_neg, neg_neg, neg_one_ne_one3, ↓reduceIte,
        negAut_mul_self]

/-- `Out(GL₃) = ℤˣ` acting on the root datum of `GL₃`: `-1 ↦ -1`. -/
def μ3 : OutGL3 →* gl3Datum.Aut := μZ

/-- `μ3` unfolded. -/
theorem μ3_apply (u : OutGL3) :
    μ3 u = if (u : ℤˣ) = 1 then 1 else negAut gl3Datum := rfl

/-- `μ3` lands in the centre of `Aut(Φ)`. -/
theorem μ3_mul_comm (u : OutGL3) (g : gl3Datum.Aut) : μ3 u * g = g * μ3 u := by
  rw [μ3_apply]
  split_ifs
  · rw [one_mul, mul_one]
  · exact negAut_mul_comm _ g

/-- `Out(GL₃)` acts on the diagonal torus through `μ3`: `ᵗt⁻¹ = t⁻¹`. -/
theorem smul_torusPoint (u : OutGL3) (t : Multiplicative XG →* ℂ) :
    u • gl3Dual.torusPoint t = gl3Dual.autTorusPoint (μ3 u) t := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact (one_smul OutGL3 _).trans (congrArg gl3Dual.torusPoint (MonoidHom.ext fun _ => rfl))
  · have h : gl3Dual.torusPoint (t.comp (-AddMonoidHom.id XG).toMultiplicative) *
        gl3Dual.torusPoint t = 1 := Units.ext <| by
      rw [Units.val_mul, coe_torusPoint, coe_torusPoint, diagonal_mul_diagonal, Units.val_one,
        ← diagonal_one]
      refine congrArg _ (funext fun a => ?_)
      show t (.ofAdd (-e a)) * t (.ofAdd (e a)) = 1
      rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    refine Units.ext ?_
    show ((gl3Dual.torusPoint t)⁻¹ : GL (Fin 3) ℂ).1ᵀ =
      (gl3Dual.torusPoint (t.comp (-AddMonoidHom.id XG).toMultiplicative)).1
    rw [inv_eq_of_mul_eq_one_left h, coe_torusPoint, diagonal_transpose]

/-- Each component `a` of `(Ĝ ⋊ Out(G))_κ` has an element that acts on `T̂` by
`μ3 (o_G(κ) a)`. -/
theorem exists_conj_kappa3 (a : ComponentGroup OutGL3 kappa3) :
    ∃ x : twistedCentralizer OutGL3 kappa3, (x : ComponentGroup OutGL3 kappa3) = a ∧
      ∀ t, x.1 * .inl (gl3Dual.torusPoint t) = .inl (gl3Dual.autTorusPoint
        (μ3 (ComponentGroup.toOut OutGL3 kappa3 a)) t) * x.1 := by
  refine ⟨⟨_, inr_mem_twistedCentralizer_kappa3 (ComponentGroup.toOut OutGL3 kappa3 a)⟩,
    clsGL3_toOut a, fun t => ?_⟩
  rw [← smul_torusPoint]
  refine SemidirectProduct.ext ?_ ?_
  · simp
  · simp

/-- The presentation of `c̄`, `c̄_H` for `G = GL₃` (quasi-split unitary form), `κ = diag(1, 1, -1)`,
`Ĥ = GL₂ × GL₁`: `Out(G)` acts on the root datum by `-1` (central, so `W ⋊ π_0(κ) = W × π_0(κ)`),
`Φ_H = {±(e₁ - e₂)}`, `W_H = W(Φ_H) ≅ S₂ ⊆ S₃`, and the lift `s a = (1, a)` (the unpinned `-1`
differs from the pinned `-w₀` by `s_{e₁ - e₂} ∈ W_H`). -/
def gl3LeviPresentation : ChevalleyPresentation gl3DatumTorsor gl3Datum μ3 where
  dual := gl3Dual
  ψ := 1
  coe_ψ a w := by
    show (w : gl3Datum.Aut) = _
    rw [μ3_mul_comm, mul_inv_cancel_right]
  ΦH := gl3PhiH
  mem_ΦH := mem_gl3PhiH_iff
  s := SemidirectProduct.inr
  right_s _ := rfl
  exists_conj a := by
    simpa only [SemidirectProduct.left_inr, OneMemClass.coe_one, one_mul] using exists_conj_kappa3 a
  ψH := 1
  coe_ψH _ w := by
    show (w : gl3Datum.weylGroup) = 1 * w * 1⁻¹
    rw [one_mul, inv_one, mul_one]

/-- The `GL₃` presentation is not degenerate: `κ ≠ 1`, `∅ ≠ Φ_H ≠ Φ`, and `π_0(κ)` acts on `t`
nontrivially (the class of `(1, -1)` acts by `-1`).
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem gl3LeviPresentation_nondegenerate :
    gl3DatumTorsor.κ ≠ 1 ∧ gl3LeviPresentation.ΦH.Nonempty ∧
      gl3LeviPresentation.ΦH ≠ Finset.univ ∧
        μ3 (ComponentGroup.toOut OutGL3 kappa3 (clsGL3 negOne3)) ≠ 1 := by
  refine ⟨kappa3_ne_one, ⟨0, by decide⟩, by decide, fun h => ?_⟩
  have hμ : (if (-1 : ℤˣ) = 1 then (1 : gl3Datum.Aut) else negAut gl3Datum) =
      negAut gl3Datum := if_neg neg_one_ne_one3
  rw [toOut_clsGL3, show μ3 negOne3 = negAut gl3Datum from hμ] at h
  have h0 := congrArg (fun g : gl3Datum.Aut => g.indexEquiv 0) h
  exact absurd h0 (by decide)

/-- For `κ = 1` in the dual group `GL₃(ℂ)` of `GL₃` the group `H` is `GL₃` itself: `Φ_H = Φ`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem ΦH_eq_univ_gl3 : ∀ (O : Type) [Group O] [MulDistribMulAction O (GL (Fin 3) ℂ)]
    [ContinuousConstSMul O (GL (Fin 3) ℂ)] (ρG : FibreTorsor.{0} Unit O)
    (E : EndoscopicDatum O diagonalTorus ρG) (μ : O →* gl3.flip.Aut)
    (S : ChevalleyPresentation E gl3.flip μ), E.κ = 1 → S.ΦH = Finset.univ :=
  fun _ _ _ _ _ _ _ S h => ΦH_eq_univ S h

/-- The outer action of the endoscopic groups of `GL₃` on `T̂` fixes `κ`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem autTorusPoint_eq_kappa_gl3 : ∀ (O : Type) [Group O] [MulDistribMulAction O (GL (Fin 3) ℂ)]
    [ContinuousConstSMul O (GL (Fin 3) ℂ)] (ρG : FibreTorsor.{0} Unit O)
    (E : EndoscopicDatum O diagonalTorus ρG) (μ : O →* gl3.flip.Aut)
    (S : ChevalleyPresentation E gl3.flip μ) (a : ComponentGroup O E.κ)
    (t : Multiplicative XG →* ℂ), S.dual.torusPoint t = E.κ → S.dual.autTorusPoint
      (((S.s a).left : gl3.flip.Aut) * μ (ComponentGroup.toOut O E.κ a)) t = E.κ :=
  fun _ _ _ _ _ _ _ S a _ ht => autTorusPoint_eq_kappa S a ht

/-- Evaluation of `ℚ[t] = Sym(ℚ ⊗ X)` at a cocharacter `y ∈ ℤ³` of the `GL₃` datum. -/
def evalGL3 (y : XG) : SymmetricAlgebra ℚ (ℚ ⊗[ℤ] XG) →ₐ[ℚ] ℚ :=
  SymmetricAlgebra.lift (Module.Dual.baseChange ℚ (gl3Datum.toLinearMap.flip y))

/-- `evalGL3 y (dα) = α(y)`. -/
theorem evalGL3_root (y : XG) (i : Fin 6) :
    evalGL3 y (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] gl3Datum.root i)) =
      ((dot3 y (gl3Root i) : ℤ) : ℚ) := by
  rw [evalGL3, SymmetricAlgebra.lift_ι_apply, Module.Dual.baseChange_apply_tmul, zsmul_eq_mul,
    mul_one]
  rfl

/-- `d(e₁ - e₂) d(e₂ - e₁)`, the discriminant `D_H` of the `GL₃` models. -/
theorem rootProduct_gl3PhiH : gl3Datum.rootProduct ℚ gl3PhiH =
    SymmetricAlgebra.ι ℚ (ℚ ⊗[ℤ] XG) ((1 : ℚ) ⊗ₜ[ℤ] gl3Datum.root 0) *
      SymmetricAlgebra.ι ℚ (ℚ ⊗[ℤ] XG) ((1 : ℚ) ⊗ₜ[ℤ] gl3Datum.root 3) := by
  rw [RootPairing.rootProduct, gl3PhiH, Finset.prod_insert (by decide), Finset.prod_singleton]

/-- `ν^*` is not onto on the `GL₃` model (`ν` is not an isomorphism, `k[c̄] ≠ k[c̄_H]`): `t(D_H)`,
`D_H = d(e₁ - e₂) d(e₂ - e₁)`, is a function on `c̄_H` but not on `c̄`, since the reflection in
`e₁ - e₃` moves it. Catches `k[c̄_H]` taken under `W ⋊ π_0(κ)`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor,
nt-con-transfer-of-stable-conjugacy-classes-endoscopic-transfer-map. -/
theorem transfer_not_surjective_gl3 :
    ¬ Function.Surjective (gl3LeviPresentation.transfer ℚ) := by
  intro hs
  obtain ⟨x, hx⟩ := hs ⟨_, t_rootProduct_ΦH_mem_endoscopicChevalleyRing gl3LeviPresentation⟩
  have hmem : gl3DatumTorsor.t ℚ _ (gl3Datum.rootProduct ℚ gl3PhiH) ∈
      gl3LeviPresentation.chevalleyRing ℚ :=
    have hv : (x : gl3DatumTorsor.coordRing ℚ XG) =
        gl3DatumTorsor.t ℚ _ (gl3Datum.rootProduct ℚ gl3PhiH) := congrArg Subtype.val hx
    hv ▸ x.2
  have h := congrFun (hmem (SemidirectProduct.inl (RootPairing.weylGroup.ofIdx gl3Datum 2)))
    (1 : ComponentGroup OutGL3 kappa3)
  change gl3Datum.symAction ℚ ((RootPairing.weylGroup.ofIdx gl3Datum 2 : gl3Datum.Aut) *
    μ3 (ComponentGroup.toOut OutGL3 kappa3 1)) (gl3Datum.rootProduct ℚ gl3PhiH) =
      gl3Datum.rootProduct ℚ gl3PhiH at h
  rw [map_one, map_one, mul_one, rootProduct_gl3PhiH, map_mul, symAction_root, symAction_root] at h
  have h0 : (RootPairing.weylGroup.ofIdx gl3Datum 2 : gl3Datum.Aut) • (0 : Fin 6) = 4 := rfl
  have h1 : (RootPairing.weylGroup.ofIdx gl3Datum 2 : gl3Datum.Aut) • (3 : Fin 6) = 1 := rfl
  have he := congrArg (evalGL3 (0, 0, 1)) h
  rw [h0, h1, map_mul, map_mul, evalGL3_root, evalGL3_root, evalGL3_root, evalGL3_root,
    ← Int.cast_mul, ← Int.cast_mul, Int.cast_inj] at he
  revert he
  decide

/-- `w₀ = s_{e₁ - e₃}`, the longest element of `W(A₂) ≅ S₃`. -/
def w0GL3 : gl3Datum.weylGroup := RootPairing.weylGroup.ofIdx gl3Datum 2

/-- `w₀² = 1`. -/
theorem w0GL3_mul_self : w0GL3 * w0GL3 = 1 :=
  mul_eq_one_iff_eq_inv.mpr (Subtype.ext (RootPairing.Equiv.reflection_inv gl3Datum 2).symm)

/-- `ℤˣ → W`, `-1 ↦ w₀`. -/
def νZ : ℤˣ →* gl3Datum.weylGroup where
  toFun u := if u = 1 then 1 else w0GL3
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp only [mul_one, one_mul, mul_neg, neg_neg, neg_one_ne_one3, ↓reduceIte,
        w0GL3_mul_self]

/-- `Out(GL₃) = ℤˣ → W`, `-1 ↦ w₀`. -/
def ν3 : OutGL3 →* gl3Datum.weylGroup := νZ

/-- `ν3` at `-1`. -/
theorem ν3_negOne3 : ν3 negOne3 = w0GL3 :=
  show (if (-1 : ℤˣ) = 1 then 1 else w0GL3) = w0GL3 from if_neg neg_one_ne_one3

/-- The pinned action `μ = -w₀` of `Out(GL₃) = ℤˣ` on the root datum of `GL₃`
(`u ↦ μ3 u · ν3 u`, `μ3` central). -/
def μPinned3 : OutGL3 →* gl3Datum.Aut where
  toFun u := μ3 u * (ν3 u : gl3Datum.Aut)
  map_one' := by rw [map_one, map_one, OneMemClass.coe_one, mul_one]
  map_mul' u v := by
    rw [map_mul, map_mul, Subgroup.coe_mul, mul_assoc, ← mul_assoc (μ3 v),
      μ3_mul_comm v (ν3 u : gl3Datum.Aut)]
    simp only [mul_assoc]

/-- `π_0(κ)` acting on `W` by conjugation through `μPinned3 ∘ o_G(κ)` (that is, by
`ν3 ∘ o_G(κ)`, `μ3` being central). -/
def ψPinned3 : ComponentGroup OutGL3 kappa3 →* MulAut gl3Datum.weylGroup :=
  MulAut.conj.comp (ν3.comp (ComponentGroup.toOut OutGL3 kappa3))

/-- The lift `s a = (w_a, a)`, `w_a = ν3(o_G(κ) a)⁻¹` (so `s a = (w₀, a)` over `-1`). -/
def sPinned3 : ComponentGroup OutGL3 kappa3 →* gl3Datum.weylGroup ⋊[ψPinned3]
    ComponentGroup OutGL3 kappa3 where
  toFun a := ⟨(ν3 (ComponentGroup.toOut OutGL3 kappa3 a))⁻¹, a⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ rfl
    show (ν3 (ComponentGroup.toOut OutGL3 kappa3 1))⁻¹ = 1
    rw [map_one, map_one, inv_one]
  map_mul' a b := by
    refine SemidirectProduct.ext ?_ rfl
    show (ν3 (ComponentGroup.toOut OutGL3 kappa3 (a * b)))⁻¹ =
      (ν3 (ComponentGroup.toOut OutGL3 kappa3 a))⁻¹ *
        MulAut.conj (ν3 (ComponentGroup.toOut OutGL3 kappa3 a))
          (ν3 (ComponentGroup.toOut OutGL3 kappa3 b))⁻¹
    rw [map_mul, map_mul, MulAut.conj_apply]
    group

/-- `w_a · μPinned3(o_G(κ) a) = μ3(o_G(κ) a)`: through the lift, `π_0(κ)` acts on `t` by
`w₀ · (-w₀) = -1`. -/
theorem sPinned3_left_mul (a : ComponentGroup OutGL3 kappa3) :
    ((sPinned3 a).left : gl3Datum.Aut) * μPinned3 (ComponentGroup.toOut OutGL3 kappa3 a) =
      μ3 (ComponentGroup.toOut OutGL3 kappa3 a) := by
  show ((ν3 (ComponentGroup.toOut OutGL3 kappa3 a))⁻¹ : gl3Datum.weylGroup) *
    (μ3 (ComponentGroup.toOut OutGL3 kappa3 a) * _) = _
  rw [μ3_mul_comm, InvMemClass.coe_inv, inv_mul_cancel_left]

/-- The pinned presentation of `c̄`, `c̄_H` for `G = GL₃` (quasi-split unitary form),
`κ = diag(1, 1, -1)`, `Ĥ = GL₂ × GL₁`: `Out(G)` acts on the root datum by the pinned `-w₀`,
`Φ_H = {±(e₁ - e₂)}`, and the lift of Lemme 1.9.1 is `s a = (w₀, a)` over `-1`, with `w₀ ∉ W_H`. -/
def gl3PinnedPresentation : ChevalleyPresentation gl3DatumTorsor gl3Datum μPinned3 where
  dual := gl3Dual
  ψ := ψPinned3
  coe_ψ a w := by
    show ((ν3 (ComponentGroup.toOut OutGL3 kappa3 a) * w *
      (ν3 (ComponentGroup.toOut OutGL3 kappa3 a))⁻¹ : gl3Datum.weylGroup) : gl3Datum.Aut) =
        μ3 _ * _ * w * (μ3 _ * _)⁻¹
    rw [Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv,
      show ∀ c n x : gl3Datum.Aut, c * n * x * (c * n)⁻¹ = c * (n * x * n⁻¹) * c⁻¹ from
        fun _ _ _ => by group,
      μ3_mul_comm, mul_inv_cancel_right]
  ΦH := gl3PhiH
  mem_ΦH := mem_gl3PhiH_iff
  s := sPinned3
  right_s _ := rfl
  exists_conj a := by simpa only [sPinned3_left_mul] using exists_conj_kappa3 a
  ψH := 1
  coe_ψH a w := by
    show (w : gl3Datum.weylGroup) = (ν3 (ComponentGroup.toOut OutGL3 kappa3 a))⁻¹ *
      MulAut.conj (ν3 (ComponentGroup.toOut OutGL3 kappa3 a)) w *
        (ν3 (ComponentGroup.toOut OutGL3 kappa3 a))⁻¹⁻¹
    rw [MulAut.conj_apply]
    group

/-- `μ3(-1) = -1`. -/
theorem μ3_negOne3 : μ3 negOne3 = negAut gl3Datum :=
  show (if (-1 : ℤˣ) = 1 then (1 : gl3Datum.Aut) else negAut gl3Datum) = negAut gl3Datum from
    if_neg neg_one_ne_one3

/-- `μPinned3(-1) = -w₀`. -/
theorem μPinned3_negOne3 : μPinned3 negOne3 = negAut gl3Datum * (w0GL3 : gl3Datum.Aut) := by
  show μ3 negOne3 * (ν3 negOne3 : gl3Datum.Aut) = _
  rw [μ3_negOne3, ν3_negOne3]

/-- The pinned `GL₃` presentation is pinned: `μ(-1) = -w₀` permutes the
base `{e₁ - e₂, e₂ - e₃}` (indices `0`, `1`), and `μ ∘ o_G(κ)` does not stabilise `Φ_H`
(`-w₀ (e₁ - e₂) = e₂ - e₃`), so only the lift `s a = (w₀, a)` brings `π_0(κ)` to `Φ_H`.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem gl3PinnedPresentation_pinned :
    μPinned3 negOne3 • (0 : Fin 6) = 1 ∧ μPinned3 negOne3 • (1 : Fin 6) = 0 ∧
      μPinned3 (ComponentGroup.toOut OutGL3 kappa3 (clsGL3 negOne3)) • (0 : Fin 6) ∉
        gl3PinnedPresentation.ΦH := by
  rw [toOut_clsGL3, μPinned3_negOne3, mul_smul, mul_smul]
  have h0 : negAut gl3Datum • (w0GL3 : gl3Datum.Aut) • (0 : Fin 6) = 1 := rfl
  refine ⟨h0, rfl, ?_⟩
  rw [h0]
  decide

/-- On the pinned `GL₃` model, `π_0(κ)` acts on `c̄_H` through a Weyl element outside `W_H`:
`s(-1) = (w₀, -1)`, `w₀ ∉ W_H`; `t(dα · d(-α)) = t(D_H) ∈ k[c̄_H]` although `(1, -1)` (acting
through `μ ∘ o_G(κ)` alone) moves it, and `t(dα) ∉ k[c̄_H]`, `α = e₁ - e₂`. A bundle with
`j(1, a) = (1, a)` cannot satisfy the second and third conjuncts together.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
theorem gl3PinnedPresentation_separation :
    (gl3PinnedPresentation.s (clsGL3 negOne3)).left ∉ gl3PinnedPresentation.weylGroupH ∧
      gl3DatumTorsor.t ℚ _ (gl3Datum.rootProduct ℚ gl3PhiH) ∈
        gl3PinnedPresentation.endoscopicChevalleyRing ℚ ∧
      gl3PinnedPresentation.act ℚ (SemidirectProduct.inr (clsGL3 negOne3))
          (gl3DatumTorsor.t ℚ _ (gl3Datum.rootProduct ℚ gl3PhiH)) ≠
        gl3DatumTorsor.t ℚ _ (gl3Datum.rootProduct ℚ gl3PhiH) ∧
      gl3DatumTorsor.t ℚ _ (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] gl3Datum.root 0)) ∉
        gl3PinnedPresentation.endoscopicChevalleyRing ℚ := by
  have hw0 : (gl3PinnedPresentation.s (clsGL3 negOne3)).left = w0GL3 := by
    show (ν3 (ComponentGroup.toOut OutGL3 kappa3 (clsGL3 negOne3)))⁻¹ = w0GL3
    rw [toOut_clsGL3, ν3_negOne3, ← mul_eq_one_iff_inv_eq, w0GL3_mul_self]
  refine ⟨fun hmem => ?_, t_rootProduct_ΦH_mem_endoscopicChevalleyRing _, fun h => ?_,
    fun hmem => ?_⟩
  · have h0 := MulAction.mem_stabilizer_set.mp
      (weylGroupH_le_stabilizer gl3PinnedPresentation hmem) 0
    rw [hw0, show w0GL3 • (0 : Fin 6) = 4 from rfl, Finset.mem_coe, Finset.mem_coe] at h0
    exact absurd (h0.mpr (by decide)) (by decide)
  · have he := congrArg (evalGL3 (1, 0, 0))
      (congrFun h (1 : ComponentGroup OutGL3 kappa3))
    change evalGL3 (1, 0, 0) (gl3Datum.symAction ℚ (((1 : gl3Datum.weylGroup) :
      gl3Datum.Aut) * μPinned3 (ComponentGroup.toOut OutGL3 kappa3 (clsGL3 negOne3)))
        (gl3Datum.rootProduct ℚ gl3PhiH)) =
      evalGL3 (1, 0, 0) (gl3Datum.rootProduct ℚ gl3PhiH) at he
    rw [OneMemClass.coe_one, one_mul, rootProduct_gl3PhiH, map_mul, symAction_root,
      symAction_root] at he
    have h0 : μPinned3 (ComponentGroup.toOut OutGL3 kappa3 (clsGL3 negOne3)) • (0 : Fin 6) = 1 :=
      gl3PinnedPresentation_pinned.1
    have h1 : μPinned3 (ComponentGroup.toOut OutGL3 kappa3 (clsGL3 negOne3)) • (3 : Fin 6) = 4 := by
      rw [toOut_clsGL3, μPinned3_negOne3, mul_smul]
      rfl
    rw [h0, h1, map_mul, map_mul, evalGL3_root, evalGL3_root, evalGL3_root, evalGL3_root,
      ← Int.cast_mul, ← Int.cast_mul, Int.cast_inj] at he
    revert he
    decide
  · have h := congrFun (hmem ⟨1, clsGL3 negOne3⟩) (1 : ComponentGroup OutGL3 kappa3)
    change gl3Datum.symAction ℚ ((((gl3PinnedPresentation.j ⟨1, clsGL3 negOne3⟩).left :
      gl3Datum.weylGroup) : gl3Datum.Aut) * μPinned3 (ComponentGroup.toOut OutGL3 kappa3
        (gl3PinnedPresentation.j ⟨1, clsGL3 negOne3⟩).right))
          (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] gl3Datum.root 0)) =
        SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] gl3Datum.root 0) at h
    rw [j_left, j_right, OneMemClass.coe_one, one_mul] at h
    change gl3Datum.symAction ℚ (((gl3PinnedPresentation.s (clsGL3 negOne3)).left :
      gl3Datum.Aut) * μPinned3 (ComponentGroup.toOut OutGL3 kappa3 (clsGL3 negOne3)))
        (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] gl3Datum.root 0)) = _ at h
    rw [show ((gl3PinnedPresentation.s (clsGL3 negOne3)).left : gl3Datum.Aut) *
        μPinned3 (ComponentGroup.toOut OutGL3 kappa3 (clsGL3 negOne3)) =
          μ3 (ComponentGroup.toOut OutGL3 kappa3 (clsGL3 negOne3)) from sPinned3_left_mul _,
      toOut_clsGL3, μ3_negOne3, symAction_root] at h
    have he := congrArg (evalGL3 (1, 0, 0)) h
    rw [show negAut gl3Datum • (0 : Fin 6) = 3 from rfl, evalGL3_root, evalGL3_root,
      Int.cast_inj] at he
    revert he
    decide

end GL3

end Endoscopy.Sanity
