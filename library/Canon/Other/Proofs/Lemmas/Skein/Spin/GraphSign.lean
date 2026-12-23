import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopicLinks
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.Spin.HorizontalKnot
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Skein.SpinStructure

/-!
# The sign of the graph knot of a loop of nonzero vectors

Homotopic loops of nonzero vectors of `F` have isotopic graph knots in `F × S¹`. So a sign of
framed links of `F × S¹` that isotopy keeps gives a sign to every element of the fundamental group
of the nonzero vectors.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Bundle Function Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- A sign of framed links that isotopy keeps, that flips at Kauffman triples and that is
multiplicative on disjoint unions. -/
structure Skein.IsFlipSign [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : ManifoldOrientation I M)
    (ε : FramedLink I M → ℤˣ) : Prop where
  isotopic : ∀ {L L' : FramedLink I M}, L.IsIsotopic L' → ε L = ε L'
  flip : ∀ {L LA LB : FramedLink I M},
    Skein.IsKauffmanTriple o L LA LB → ε LA = -ε L ∧ ε LB = -ε L
  union : ∀ (L L' : FramedLink I M) (h : Disjoint L.image L'.image),
    ε (L.union L' h) = ε L * ε L'

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

namespace NonzeroTangent

/-- The nonzero vectors are open in the tangent bundle. -/
theorem isOpen_setOf_ne_zero : IsOpen {v : TangentBundle I F | v.2 ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun v hv => ?_
  set e := trivializationAt E (TangentSpace I : F → Type _) v.proj
  have hsrc : v ∈ e.source :=
    (e.mem_source).2 (mem_baseSet_trivializationAt E (TangentSpace I : F → Type _) v.proj)
  have hiff : ∀ w ∈ e.source, (e w).2 = 0 ↔ w.2 = 0 := fun w hw => by
    have hb := (e.mem_source).1 hw
    rw [show (e w).2 = e.continuousLinearEquivAt ℝ w.proj hb w.2 from rfl,
      ContinuousLinearEquiv.map_eq_zero_iff]
  refine Filter.mem_of_superset ((e.open_source.inter
    ((e.continuousOn.isOpen_inter_preimage e.open_source
      (isOpen_compl_singleton.preimage continuous_snd)))).mem_nhds
        ⟨hsrc, hsrc, fun h => hv ((hiff v hsrc).1 h)⟩) ?_
  rintro w ⟨hw, -, h⟩
  exact fun h0 => h ((hiff w hw).2 h0)

variable (I F) in
/-- The nonzero vectors as an open part of the tangent bundle. -/
def opens : TopologicalSpace.Opens (TangentBundle I F) := ⟨_, isOpen_setOf_ne_zero⟩

/-- Every loop class of nonzero vectors contains a smooth loop of period one. -/
theorem exists_smooth_loop {v₀ : NonzeroTangent I F}
    (g : FundamentalGroup (NonzeroTangent I F) v₀) :
    ∃ u : ℝ → NonzeroTangent I F, ContMDiff 𝓘(ℝ) I.tangent ∞ (fun t => (u t).1) ∧
      Periodic u 1 ∧ LoopRepresents u g := by
  let g' : FundamentalGroup (opens I F) (v₀ : opens I F) := g
  obtain ⟨f, hf, hper, hrep⟩ := Skein.exists_smooth_loopRepresents (I := I.tangent) g'
  exact ⟨f, contMDiff_subtype_val.comp hf, hper, hrep⟩

end NonzeroTangent

namespace Skein

/-- Loops of nonzero vectors that represent one class have isotopic graph knots. -/
theorem isIsotopic_graphKnot [FiniteDimensional ℝ E] {v₀ : NonzeroTangent I F}
    {g : FundamentalGroup (NonzeroTangent I F) v₀} {u u' : ℝ → NonzeroTangent I F}
    (hu : ContMDiff 𝓘(ℝ) I.tangent ∞ (fun t => (u t).1)) (hp : Periodic u 1)
    (hu' : ContMDiff 𝓘(ℝ) I.tangent ∞ (fun t => (u' t).1)) (hp' : Periodic u' 1)
    (hg : LoopRepresents u g) (hg' : LoopRepresents u' g) :
    (isHorizontalKnot_graph hu (fun t => congrArg Subtype.val (hp t)) fun t => (u t).2).knot
      |>.IsIsotopic
    (isHorizontalKnot_graph hu' (fun t => congrArg Subtype.val (hp' t))
      fun t => (u' t).2).knot := by
  let N := NonzeroTangent.opens I F
  let γ : ℝ → N := fun t => u t
  let γ' : ℝ → N := fun t => u' t
  let g₀ : FundamentalGroup N (v₀ : N) := g
  have hrg : LoopRepresents γ g₀ := hg
  have hrg' : LoopRepresents γ' g₀ := hg'
  have hsu : ContMDiff 𝓘(ℝ) I.tangent ∞ γ := (ContMDiff.subtypeVal_comp_iff N γ).1 hu
  have hsu' : ContMDiff 𝓘(ℝ) I.tangent ∞ γ' := (ContMDiff.subtypeVal_comp_iff N γ').1 hu'
  obtain ⟨Φ, hΦ, hΦper, h₀, h₁⟩ := exists_smooth_homotopy (I := I.tangent) hrg hrg'
    (fun t => hp t) (fun t => hp' t) hsu hsu'
  let U : ℝ × ℝ → TangentBundle I F := fun p => (Φ p).proj.1
  have hU : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ U :=
    contMDiff_subtype_val.comp
      ((Bundle.contMDiff_proj (IB := I.tangent) (TangentSpace I.tangent : N → Type _)).comp hΦ)
  refine isIsotopic_knot_of_family hU contDiff_snd (fun r _ => isHorizontalKnot_graph
    (hU.comp (contDiff_const.prodMk contDiff_id).contMDiff)
    (fun t => congrArg (fun w => (w : TangentBundle I.tangent N).proj.1) (hΦper r t))
    fun t => (Φ (r, t)).proj.2) _ _ (fun t => congrArg Subtype.val (h₀ 0 (by norm_num) t))
    (fun t => congrArg Subtype.val (h₁ 1 (by norm_num) t)) (fun _ => rfl) (fun _ => rfl)

/-- A sign that isotopy keeps gives one sign to the graph knots of all loops of one class. -/
theorem exists_graphSign [FiniteDimensional ℝ E] {v₀ : NonzeroTangent I F}
    (ε : FramedLink (I.prod (𝓡 1)) (F × Circle) → ℤˣ)
    (hε : ∀ {L L' : FramedLink (I.prod (𝓡 1)) (F × Circle)}, L.IsIsotopic L' → ε L = ε L') :
    ∃ q : FundamentalGroup (NonzeroTangent I F) v₀ → ℤˣ,
      ∀ (g) (u : ℝ → NonzeroTangent I F)
        (hu : IsHorizontalKnot (fun t => (u t).1) id),
        LoopRepresents u g → ε hu.knot = q g := by
  choose r hr hrp hrr using fun g : FundamentalGroup (NonzeroTangent I F) v₀ =>
    NonzeroTangent.exists_smooth_loop g
  refine ⟨fun g => ε (isHorizontalKnot_graph (hr g) (fun t => congrArg Subtype.val (hrp g t))
    fun t => (r g t).2).knot, fun g u hu hg => ?_⟩
  exact hε (isIsotopic_graphKnot hu.smooth (fun t => Subtype.ext (hu.periodic t)) (hr g) (hrp g)
    hg (hrr g))

end Skein

end Canon

end
