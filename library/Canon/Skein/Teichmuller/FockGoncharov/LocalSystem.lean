import Canon.Skein.Teichmuller.FockGoncharov.Configuration
import Canon.Skein.Teichmuller.Higher.ModuliSpace
import Canon.AlgebraicTopology.FactorizationHomology.CharacterStack
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.GLocalSystem
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Canon.Skein.Teichmuller.FockGoncharov.Surface
noncomputable section
open MulOpposite CategoryTheory
open scoped commutatorElement
universe u v w
section LocalSystem
variable (G : Type v) [Group G] [TopologicalSpace G] [DiscreteTopology G]
namespace GLocalSystem
variable {G} {X : Type u} [TopologicalSpace X] (L : GLocalSystem G X) (P : Subgroup G)
abbrev quotientBundle : Type (max u v) := MulAction.orbitRel.Quotient P.op L.E
def quotientBundle.proj : L.quotientBundle P → X :=
  Quotient.lift L.proj fun _ b h => by
    obtain ⟨m, hm⟩ := h; rw [← hm]; exact L.proj_smul (m : Gᵐᵒᵖ) b
def FlatSection (Y : Set X) : Type _ :=
  {β : Y → L.quotientBundle P // Continuous β ∧ ∀ y, quotientBundle.proj L P (β y) = y}
variable (G) in
/-- A framed `G`-local system on the pair `(X, Y)`: a `G`-local system `L` on `X`, with `G` acting
on the right, together with a flat section over `Y` of the quotient bundle `L / P`. In the source
`X` is a compact oriented surface `S`, `Y` is the punctured boundary `∂Ŝ`, the boundary of `S`
without the marked points, and `P` is a Borel subgroup `B`, so that `L / P` is the flag bundle
`L_B = L ×_G (G / B)`.

Convention: the group is the discrete group of points, so flat sections are continuous ones; any space, subset and subgroup are allowed, the source's case being the one described.

See more: fock-goncharov-moduli-local-systems p.8
See more: fock-goncharov-moduli-local-systems p.7
See more: fock-goncharov-moduli-local-systems p.8 -/
structure Flagged (P : Subgroup G) (Y : Set X) where
  /-- The local system `L`. -/
  toGLocalSystem : GLocalSystem G X
  /-- The flat section `β` of `L / P` over `Y`. -/
  flag : toGLocalSystem.FlatSection P Y
def Flagged.Iso {P : Subgroup G} {Y : Set X} (F F' : Flagged G P Y) : Prop :=
  ∃ f : F.toGLocalSystem.E ≃ₜ F'.toGLocalSystem.E,
    (∀ p, F'.toGLocalSystem.proj (f p) = F.toGLocalSystem.proj p) ∧
    (∀ (g : Gᵐᵒᵖ) p, f (g • p) = g • f p) ∧
    ∀ y p, F.flag.1 y = Quotient.mk _ p → F'.flag.1 y = Quotient.mk _ (f p)
variable (G) in
/-- The moduli space `X_{G,Ŝ}` of framed `G`-local systems on `(X, Y)`: a point is an isomorphism
class of framed pairs `(L, β)`.

See more: fock-goncharov-moduli-local-systems p.8
See more: fock-goncharov-moduli-local-systems p.7
See more: fock-goncharov-moduli-local-systems p.8
Convention: the points over a field are those of the group of its points; algebraic and stack structures are not carried; `X` is any space, `Y` any subset and `P` any subgroup, the source's case being a surface, its punctured boundary and a Borel subgroup. -/
def Flagged.moduli (P : Subgroup G) (Y : Set X) : Type _ :=
  Quot (Flagged.Iso (G := G) (P := P) (Y := Y))
end GLocalSystem
end LocalSystem
variable (G : Type*) [Group G]
namespace GLocalSystem
abbrev monodromicStack (X : Type*) [TopologicalSpace X] (x : X) : Type _ :=
  ActionCategory (ConjAct G) (FundamentalGroup.Concat X x →* G)
end GLocalSystem
variable (B : Subgroup G) (g n : ℕ) {J : Type*} (hole : J → Option (Fin n))
@[ext] structure FramedRepresentation where
  α : Fin g → G
  β : Fin g → G
  γ : Fin n → G
  flag : J → G ⧸ B
  relation : (List.ofFn fun i => ⁅α i, β i⁆).prod * (List.ofFn γ).prod = 1
  mem_stabilizer : ∀ j k, hole j = some k → γ k • flag j = flag j
instance : MulAction G (FramedRepresentation G B g n hole) where
  smul x r := ⟨fun i => x * r.α i * x⁻¹, fun i => x * r.β i * x⁻¹, fun k => x * r.γ k * x⁻¹,
    fun j => x • r.flag j, by
      simpa only [map_mul, map_one, map_list_prod, List.map_ofFn, Function.comp_def,
        map_commutatorElement, MulAut.conj_apply] using congrArg (MulAut.conj x) r.relation,
    fun j k h => by rw [mul_smul, mul_smul, inv_smul_smul, r.mem_stabilizer j k h]⟩
  one_smul r := FramedRepresentation.ext (funext fun i => show 1 * r.α i * 1⁻¹ = _ by group)
    (funext fun i => show 1 * r.β i * 1⁻¹ = _ by group)
    (funext fun k => show 1 * r.γ k * 1⁻¹ = _ by group) (funext fun j => one_smul G (r.flag j))
  mul_smul x y r := FramedRepresentation.ext
    (funext fun i => show x * y * r.α i * (x * y)⁻¹ = x * (y * r.α i * y⁻¹) * x⁻¹ by group)
    (funext fun i => show x * y * r.β i * (x * y)⁻¹ = x * (y * r.β i * y⁻¹) * x⁻¹ by group)
    (funext fun k => show x * y * r.γ k * (x * y)⁻¹ = x * (y * r.γ k * y⁻¹) * x⁻¹ by group)
    (funext fun j => mul_smul x y (r.flag j))
abbrev FramedRepresentation.stack : Type _ := ActionCategory G (FramedRepresentation G B g n hole)
abbrev framingClass (π C : Type*) [Group π] [MulAction π C] : Type _ :=
  MulAction.orbitRel.Quotient G (MulAction.EquivariantPair π G C (G ⧸ B))
def universalMonodromy (𝒢 : CommRingCat.{u} ⥤ GrpCat.{u}) {R : CommRingCat.{u}} [IsDomain R]
    {π : Type*} [Group π] (ρ : π →* 𝒢.obj R) (γ : π) :
    ConjClasses (𝒢.obj (CommRingCat.of (FractionRing R))) :=
  ConjClasses.mk ((𝒢.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).hom (ρ γ))
namespace FramedRepresentation
variable {G B g n hole} (U : Subgroup G) [(U.subgroupOf B).Normal]
def cartanProjection (r : FramedRepresentation G B g n hole) (j : {j : J // (hole j).isSome}) :
    ConjClasses (B ⧸ U.subgroupOf B) :=
  ConjClasses.mk (QuotientGroup.mk ⟨(r.flag j).out⁻¹ * r.γ ((hole j).get j.2) * (r.flag j).out, by
    have h := r.mem_stabilizer j _ (Option.some_get j.2).symm
    rw [← QuotientGroup.out_eq' (r.flag j), MulAction.Quotient.smul_mk, QuotientGroup.eq] at h
    simpa only [smul_eq_mul, mul_inv_rev, inv_inv, mul_assoc] using B.inv_mem h⟩)
def IsUnipotent (r : FramedRepresentation G B g n hole) : Prop :=
  (∀ k, ∃ x : G, x⁻¹ * r.γ k * x ∈ U) ∧ ∀ j, r.cartanProjection U j = 1
variable (G B g n hole) in
abbrev unipotentStack : Type _ :=
  ObjectProperty.FullSubcategory fun p : stack G B g n hole => p.back.IsUnipotent U
end FramedRepresentation
namespace FramedRepresentation
variable {G} in
theorem commutator_subgroupOf_normal : ((⁅B, B⁆ : Subgroup G).subgroupOf B).Normal where
  conj_mem n hn b := by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have h := Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator b.2 n.2) hn
    rw [commutatorElement_def, inv_mul_cancel_right] at h
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h
abbrev unipotentFramedStack : Type _ :=
  haveI := commutator_subgroupOf_normal B
  unipotentStack G B g n hole ⁅B, B⁆
end FramedRepresentation
