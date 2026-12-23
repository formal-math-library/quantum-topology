import Canon.Analysis.MConvolution
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.LocallyConstant.Basic


open MeasureTheory

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

def smoothCompactSupport (G : Type u) [TopologicalSpace G] : Submodule ℂ (G → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.comp (c • ·), hf.2.smul_left⟩

noncomputable abbrev heckeConvolution [MeasurableSpace G] (μ : Measure G) (f h : G → ℂ) : G → ℂ :=
  mconvolution f h (ContinuousLinearMap.mul ℂ ℂ) μ

noncomputable def doubleCosetIndicator (K : Subgroup G) (γ : G) : G → ℂ :=
  (DoubleCoset.doubleCoset γ (K : Set G) (K : Set G)).indicator 1

noncomputable def Subgroup.heckeIndicator [IsTopologicalGroup G] (K : Subgroup G)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) : smoothCompactSupport G :=
  ⟨(K : Set G).indicator 1,
    (LocallyConstant.indicator (LocallyConstant.const G (1 : ℂ))
      ⟨K.isClosed_of_isOpen ho, ho⟩).isLocallyConstant,
    HasCompactSupport.intro' hc (K.isClosed_of_isOpen ho)
      fun _ hx => Set.indicator_of_notMem hx _⟩

noncomputable def heckeIdempotent [MeasurableSpace G] (μ : Measure G) (K : Subgroup G) : G → ℂ :=
  ((μ.real (K : Set G) : ℂ)⁻¹) • (K : Set G).indicator 1

noncomputable def heckeBiInvariant [MeasurableSpace G] (μ : Measure G) (K : Subgroup G) :
    Set (G → ℂ) :=
  (fun f => heckeConvolution μ (heckeConvolution μ (heckeIdempotent μ K) f)
    (heckeIdempotent μ K)) '' (smoothCompactSupport G : Set (G → ℂ))

def Module.IsNondegenerate {A M : Type*} [AddCommMonoid M] (act : A → M → M) : Prop :=
  AddSubmonoid.closure (Set.range fun p : A × M => act p.1 p.2) = ⊤

structure HeckeRepresentation [MeasurableSpace G] (μ : Measure G) (V : Type*) [AddCommGroup V]
    [Module ℂ V] where
  act : smoothCompactSupport G →ₗ[ℂ] Module.End ℂ V
  map_conv (f h : smoothCompactSupport G)
    (hfh : heckeConvolution μ f h ∈ smoothCompactSupport G) : act ⟨_, hfh⟩ = act f * act h

namespace HeckeRepresentation

variable [MeasurableSpace G] {μ : Measure G} {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def fixedVectors [IsTopologicalGroup G] (π : HeckeRepresentation μ V)
    (K : Subgroup G) (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) : Submodule ℂ V :=
  LinearMap.range (π.act (K.heckeIndicator hc ho))

def IsAdmissible [IsTopologicalGroup G] (π : HeckeRepresentation μ V) : Prop :=
  Module.IsNondegenerate (fun (f : smoothCompactSupport G) (v : V) => π.act f v) ∧
    ∀ (K : Subgroup G) (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)),
      FiniteDimensional ℂ (π.fixedVectors K hc ho)

end HeckeRepresentation

noncomputable def fundamentalIdempotent {K W : Type*} [Group K] [MeasurableSpace K] (μ : Measure K)
    [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ K W) : K → ℂ :=
  fun k => ((Module.finrank ℂ W : ℂ) / (μ.real Set.univ : ℂ)) * LinearMap.trace ℂ W (σ k⁻¹)

def Subgroup.IsMaximalCompact (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ ∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K

def Subgroup.CompactOpenBasis (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  (nhds (1 : G)).HasBasis (fun K : Subgroup G => IsOpen (K : Set G) ∧ IsCompact (K : Set G))
    (fun K => (K : Set G))

namespace Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def IsSmooth (ρ : Representation ℂ G V) : Prop :=
  ∀ v : V, ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ k ∈ K, ρ k v = v

def IsAdmissible (ρ : Representation ℂ G V) : Prop :=
  (Subgroup.CompactOpenBasis G ∧ ρ.IsSmooth) ∧ ∀ K : Subgroup G, IsCompact (K : Set G) →
    IsOpen (K : Set G) → FiniteDimensional ℂ (Representation.invariants (ρ.comp K.subtype))

def smoothDual (ρ : Representation ℂ G V) : Submodule ℂ (Module.Dual ℂ V) where
  carrier := {l | ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ k ∈ K, ρ.dual k l = l}
  zero_mem' := ⟨⊤, isOpen_univ, fun _ _ => map_zero _⟩
  add_mem' := fun ⟨K, hK, h⟩ ⟨L, hL, h'⟩ =>
    ⟨K ⊓ L, hK.inter hL, fun k hk => by rw [map_add, h k hk.1, h' k hk.2]⟩
  smul_mem' c _ := fun ⟨K, hK, h⟩ => ⟨K, hK, fun k hk => by rw [map_smul, h k hk]⟩

def smoothDualInvariantForms (ρ : Representation ℂ G V) (H : Subgroup G) :
    Submodule ℂ (Module.Dual ℂ ρ.smoothDual) where
  carrier := {ℓ | ∀ h ∈ H, ∀ (l : ρ.smoothDual) (hl : ρ.dual h l ∈ ρ.smoothDual), ℓ ⟨_, hl⟩ = ℓ l}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' ha hb h hh l hl := by
    rw [LinearMap.add_apply, LinearMap.add_apply, ha h hh l hl, hb h hh l hl]
  smul_mem' c ℓ hℓ h hh l hl := by rw [LinearMap.smul_apply, LinearMap.smul_apply, hℓ h hh l hl]

def IsCentralCharacter (ρ : Representation ℂ G V) (ω : Subgroup.center G →* ℂˣ) : Prop :=
  Continuous (fun z => (ω z : ℂ)) ∧ ∀ z : Subgroup.center G, ρ z = (ω z : ℂ) • 1

end Representation

def Subgroup.IsGelfandPair (H : Subgroup G) : Prop :=
  Subgroup.CompactOpenBasis G ∧ IsClosed (H : Set G) ∧ ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V), ρ.IsAdmissible → ρ.IsIrreducible →
      Module.rank ℂ (Representation.invariants (Representation.dual (ρ.comp H.subtype))) *
        Module.rank ℂ (ρ.smoothDualInvariantForms H) ≤ 1
