import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.NullClass
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.SignMap

/-!
# The sign map is multiplicative on diagrams of winding class zero

Crossingless diagrams of winding class zero have offsets, a stack of two has the sum of the
offsets, and the corrected degree adds up; so the sign map respects the products of their skeins.
-/

noncomputable section

open Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E F] [IsManifold 𝓘(ℝ, E) ∞ F]
  {o : ManifoldOrientation 𝓘(ℝ, E) F} {G : BandData F} {R : Type*} [CommRing R] {A B : Rˣ} {i : R}

/-- The crossingless diagrams whose band counts have winding class zero. -/
def nullDiagrams (G : BandData F) {M : Type*} [Zero M]
    (W : (Fin G.numEdges → ZMod 2) → M) :
    Set (List (Port (Fin G.numEdges) × Port (Fin G.numEdges))) :=
  {l | IsState G.sideDisc l ∧ IsCrossingless G.sidePos l ∧
    W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) = 0}

/-- **The sign map is multiplicative on the span of the crossingless diagrams of winding class
zero.** -/
theorem IsBandGraph.signMap_mul (hG : IsBandGraph o G) (hi : i * i = -1) (hB : (B : R) = i * A)
    {Θ : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R B}
    (hΘ : ∀ P : SimpleDiagram 𝓘(ℝ, E) F, Θ (SkeinAlgebra.mk o R A P.flatLift) =
      (-1 : R) ^ P.numComponents • SkeinAlgebra.mk o R B P.flatLift)
    (hdA : ∀ γ : SimpleClosedCurve 𝓘(ℝ, E) F, γ.BoundsDisc →
      SkeinAlgebra.mk o R A γ.flatLift = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • 1)
    (hdB : ∀ γ : SimpleClosedCurve 𝓘(ℝ, E) F, γ.BoundsDisc →
      SkeinAlgebra.mk o R B γ.flatLift = -((B : R) ^ 2 + (↑B⁻¹ : R) ^ 2) • 1)
    (hvA : IsKauffmanValue G.sidePos G.sideDisc A⁻¹ (diagramSkein o R A G))
    (hvB : IsKauffmanValue G.sidePos G.sideDisc B⁻¹ (diagramSkein o R B G))
    {W : (Fin G.numEdges → ZMod 2) →+
      (CompactCircleMap 𝓘(ℝ, E) F → ZMod 2)}
    (hW : ∀ p l, IsState G.sideDisc l → ∀ Λ, G.IsAdmissible Λ l →
      ∀ L : FramedLink (𝓘(ℝ, E).prod 𝓘(ℝ)) (F × openUnitInterval),
        L.support = G.supportSet 𝓘(ℝ, E) Λ l → L.windingSign (fun x => p.1 x.1) = (-1) ^
          (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val)
    {x y : SkeinAlgebra o R A}
    (hx : x ∈ Submodule.span R (diagramSkein o R A G '' nullDiagrams G W))
    (hy : y ∈ Submodule.span R (diagramSkein o R A G '' nullDiagrams G W)) :
    Θ (x * y) = Θ x * Θ y := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | smul r a _ ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]
  | mem a ha =>
    obtain ⟨l, ⟨hl, hlc, hlW⟩, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
    | smul r a _ ha => rw [mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
    | mem b hb =>
      obtain ⟨m₀, ⟨hm₀, hmc₀, hmW₀⟩, rfl⟩ := hb
      -- the lower diagram on strands beside those of the upper
      set N := ((ends l).map fun p => p.1.2).sum + 1
      let f : Fin G.numEdges → ℕ → ℕ := fun _ j => j + N
      have hf : ∀ b, StrictMonoOn (f b) {j | ((b, j), false) ∈ ends m₀} := fun b u _ v _ huv =>
        Nat.add_lt_add_right huv N
      obtain ⟨hm, hme, -⟩ := hm₀.map_relabel fun b => (hf b).injOn
      set m := m₀.map (Prod.map (relabel f) (relabel f)) with hmdef
      have hout : ∀ p ∈ ends l, p ∉ ends m := fun p hp hq => by
        rw [hme, List.mem_map] at hq
        obtain ⟨q, -, rfl⟩ := hq
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p => p.1.2) hp)
        simp only [relabel, f, N] at this
        omega
      have hmc : IsCrossingless G.sidePos m := by
        rintro _ hu _ hv
        obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
        obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
        rw [cross_relabel o hG hm₀ f hf hu' hv']
        exact hmc₀ u hu' v hv'
      have hmW : W (fun e => (((ends m).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) = 0 :=
          by
        rw [hme]
        simp only [List.countP_map]
        exact hmW₀
      have hnd : (ends (l ++ m)).Nodup := by
        rw [ends_append]
        exact List.nodup_append.2 ⟨hl.nodup, hm.nodup, fun p hp q hq e => hout p hp (e ▸ hq)⟩
      have hlm : IsState G.sideDisc (l ++ m) := by
        refine ⟨hnd, fun p hp => ?_, fun u hu => ?_⟩
        · rw [ends_append, List.mem_append] at hp ⊢
          exact hp.imp (hl.partner_mem p) (hm.partner_mem p)
        · rcases List.mem_append.1 hu with hu | hu
          exacts [hl.disc_eq u hu, hm.disc_eq u hu]
      obtain ⟨c, hc⟩ := hG.exists_isOffset_of_windingCharacter_eq_zero hW hl hlW
      obtain ⟨c', hc'⟩ := hG.exists_isOffset_of_windingCharacter_eq_zero hW hm hmW
      have hpos := hG.sidePos_injective
      have hmono : ∀ s t, G.sidePos s ≤ G.sidePos t → G.sideDisc s ≤ G.sideDisc t :=
        fun _ _ => G.sideDisc_mono
      have h4 : (-i) ^ 4 = 1 :=
          by rw [Even.neg_pow ⟨2, rfl⟩, pow_succ, pow_succ, pow_two, hi]; simp [hi]
      rw [← diagramSkein_relabel o R A hG hm₀ f hf, ← hmdef,
        ← diagramSkein_append o R A hG hl hm hlm,
        signMap_diagramSkein_eq hi hB hG hΘ hdA hdB hvA hvB hlm (hc.add hnd hc'),
        signMap_diagramSkein_eq hi hB hG hΘ hdA hdB hvA hvB hl hc,
        signMap_diagramSkein_eq hi hB hG hΘ hdA hdB hvA hvB hm hc',
        diagramSkein_append o R B hG hl hm hlm, smul_mul_smul_comm,
        offsetDegree_append hpos hmono hl hm hnd hc hc' (hl.isAlternating hpos hlc c)
          (hm.isAlternating hpos hmc c'), pow_val_add h4, List.length_append, pow_add,
        mul_mul_mul_comm]

end Canon.Skein.BandModel

end
