import Canon.Skein.QuantumTrace.ChekhovFock
import Canon.Skein.Algebra.Transparent
import Canon.Skein.WRT.Representation
import Canon.Skein.WRT.SolidTorus
import Canon.Skein.Link.FramedSubmanifold
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

namespace LinearMap
variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
def scalarUnits : Subgroup (Module.End K V)ˣ :=
  (Units.map (algebraMap K (Module.End K V)).toMonoidHom).range
instance : (scalarUnits K V).Normal where
  conj_mem := by
    intro n hn g
    obtain ⟨c, rfl⟩ := MonoidHom.mem_range.1 hn
    refine ⟨c, Units.ext ?_⟩
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mul]
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
abbrev ProjGenLinGroup : Type _ := GeneralLinearGroup K V ⧸ scalarUnits K V
end LinearMap
def torusSkewForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun a b => a.2 * b.1 - a.1 * b.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
namespace SurfaceLink
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {L : SurfaceLink 𝓝 F}

def surgeryExterior (N : L.Collar) : Set F := (⋃ j, N.toFun j '' {x | x.2 ≠ 0 ∧ x.2 ≠ 1})ᶜ
def SurgeryRel (N : L.Collar) :
    surgeryExterior N ⊕ (Σ _ : L.ι × Bool, Metric.closedBall (0 : ℂ) 1) →
      surgeryExterior N ⊕ (Σ _ : L.ι × Bool, Metric.closedBall (0 : ℂ) 1) → Prop
  | .inl x, .inr ⟨(j, b), z⟩ =>
    ∃ θ : Circle, (z : ℂ) = θ ∧ (x : F) = N.toFun j (θ, if b then 1 else 0)
  | _, _ => False
abbrev surgeredSurface (N : L.Collar) : Type _ := Quot (SurgeryRel N)
def surgeryMarkedPoint (N : L.Collar) (j : L.ι) (b : Bool) : surgeredSurface N :=
  Quot.mk _ (.inr ⟨(j, b), ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩)
end SurfaceLink

def admissibleColoringPolytope {V E : Type*} (t : V → Fin 3 → E) : Set (E → ℝ) :=
  {τ | (∀ e, τ e ∈ Icc 0 1) ∧ ∀ v, (∀ i : Fin 3, τ (t v i) ≤ τ (t v (i + 1)) + τ (t v (i + 2))) ∧
    τ (t v 0) + τ (t v 1) + τ (t v 2) ≤ 2}
def admissibleParityLattice {V E : Type*} (t : V → Fin 3 → E) : Set (E → ℤ) :=
  {c | ∀ v, Odd (c (t v 0) + c (t v 1) + c (t v 2))}
