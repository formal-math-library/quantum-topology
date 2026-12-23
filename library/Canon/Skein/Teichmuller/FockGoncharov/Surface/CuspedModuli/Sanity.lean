import Canon.Skein.Teichmuller.FockGoncharov.Surface.CuspedModuli
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open Set Topology Filter
open scoped Manifold MatrixGroups UpperHalfPlane ContDiff

namespace FockGoncharovSurfaceSanity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Every boundary component of an all-cusped metric is cuspidal. -/
theorem cuspedHyperbolicStructure_isCuspidal [CompactSpace S] [T2Space S] {o : DiscOrientation S}
    (μ : CuspedHyperbolicStructure 𝓜 o) {x : S}
    (hx : x ∈ 𝓜.boundary S) : μ.toGXStructure.IsCuspidal x :=
  μ.isCuspidal x hx

/-- The empty surface, with its empty atlas. -/
local instance : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty

instance : IsEmpty (𝓘(ℝ, ℂ).interior Empty) := ⟨fun x => x.1.elim⟩

/-- The empty orientation of the empty surface. -/
def emptyOrientation : DiscOrientation Empty where
  discs := ∅
  isEmbedding _ h := h.elim
  isotopy_mem _ _ h := h.elim
  covers x := x.elim
  swap_notMem _ h := h.elim

/-- The empty surface with its empty all-cusped metric: a degenerate witness, with no holes and no
chart. -/
def cuspedEmpty : CuspedHyperbolicStructure 𝓘(ℝ, ℂ) emptyOrientation where
  toGXStructure :=
    { atlas := ∅
      isOpen_source := fun _ h => h.elim
      target_subset_closure_interior := fun _ h => h.elim
      exists_mem_source := fun x => isEmptyElim x
      transition := fun _ h => h.elim }
  isCuspidal x := x.elim
  isOriented _ h := h.elim

/-- Metrics related by an isometry of `S°` isotopic to the identity in `Homeo(S°)` are the same
point of `T_S^u`. -/
theorem teichmullerCorner_mk_eq [CompactSpace S] [T2Space S] {o : DiscOrientation S}
    (μ μ' : CuspedHyperbolicStructure 𝓜 o) (h : 𝓜.interior S ≃ₜ 𝓜.interior S)
    (hi : (Homeomorph.refl _).IsotopicB h) (hh : μ.toGXStructure.IsIsometry μ'.toGXStructure h) :
    (Quot.mk _ μ : CuspedHyperbolicStructure.TeichmullerCorner 𝓜 o) = Quot.mk _ μ' :=
  Quot.sound ⟨h, hi, hh⟩

/-- Metrics related by any isometry of `S°` are the same point of `M_S` (`Γ_S` is divided out). -/
theorem moduli_mk_eq [CompactSpace S] [T2Space S] {o : DiscOrientation S}
    (μ μ' : CuspedHyperbolicStructure 𝓜 o) (h : 𝓜.interior S ≃ₜ 𝓜.interior S)
    (hh : μ.toGXStructure.IsIsometry μ'.toGXStructure h) :
    (Quot.mk _ μ : CuspedHyperbolicStructure.Moduli 𝓜 o) = Quot.mk _ μ' :=
  Quot.sound ⟨h, hh⟩

/-- `M_S` is a quotient of `T_S^u`. -/
theorem exists_teichmullerCorner_to_moduli [CompactSpace S] [T2Space S] {o : DiscOrientation S} :
    ∃ π : CuspedHyperbolicStructure.TeichmullerCorner 𝓜 o → CuspedHyperbolicStructure.Moduli 𝓜 o,
      ∀ μ, π (Quot.mk _ μ) = Quot.mk _ μ :=
  ⟨Quot.lift (fun μ => Quot.mk _ μ) fun _ _ ⟨h, _, hh⟩ => Quot.sound ⟨h, hh⟩, fun _ => rfl⟩

/-- The Hausdorff hypothesis is an argument of the structure itself: the structure applied to it
explicitly is the structure. (Fails if `[T2Space S]` is dropped from the header.) -/
theorem cuspedHyperbolicStructure_binder [CompactSpace S] (h : T2Space S) (o : DiscOrientation S) :
    @CuspedHyperbolicStructure E H _ _ _ 𝓜 S _ _ _ h o = CuspedHyperbolicStructure 𝓜 o :=
  rfl

end FockGoncharovSurfaceSanity
