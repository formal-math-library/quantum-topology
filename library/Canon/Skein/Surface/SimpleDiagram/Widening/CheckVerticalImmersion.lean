import Canon.Skein.Surface.SimpleDiagram


noncomputable section

open Set unitInterval Topology Filter

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)
local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace SimpleDiagramCheck.VerticalImmersion

variable {F : Type*} [TopologicalSpace F]

theorem continuous_band : Continuous FramedLink.band := by
  unfold FramedLink.band
  exact Continuous.subtype_mk (by fun_prop) _

theorem band_half : FramedLink.band ½ = ½ := Subtype.ext (by norm_num [FramedLink.band])

theorem exists_nhds_injOn_of_vertical {S : Set ℝ} (L : FramedLink (F × S)) (k : L.ι)
    (hv : ∀ θ s, (L.toFun k (θ, FramedLink.band s, ½)).1 = (L.toFun k (θ, ½, ½)).1)
    (θ : Circle) : ∃ U ∈ 𝓝 θ, InjOn (fun θ' => (L.toFun k (θ', ½, ½)).1) U := by
  let H : Circle × I → ℝ := fun p => ((L.toFun k (p.1, p.2, ½)).2 : ℝ)
  have hHc : Continuous H := by
    show Continuous fun p : Circle × I => ((L.toFun k (p.1, p.2, ½)).2 : ℝ)
    fun_prop
  have hc : ∀ θ, Continuous fun s : I => H (θ, FramedLink.band s) := fun θ =>
    hHc.comp (continuous_const.prodMk continuous_band)
  have hinj : ∀ θ, Function.Injective fun s : I => H (θ, FramedLink.band s) := by
    intro θ s s' h
    have h2 : L.toFun k (θ, FramedLink.band s, ½) = L.toFun k (θ, FramedLink.band s', ½) :=
      Prod.ext (by rw [hv, hv]) (Subtype.ext h)
    obtain ⟨-, h3⟩ := Prod.mk.inj
      (@L.injective (k, θ, FramedLink.band s, ½) (k, θ, FramedLink.band s', ½) h2)
    obtain ⟨-, h4⟩ := Prod.mk.inj h3
    obtain ⟨h5, -⟩ := Prod.mk.inj h4
    have h6 := congrArg Subtype.val h5
    simp only [FramedLink.band] at h6
    exact Subtype.ext (by linarith)
  have h0 : (0 : I) < ½ := by rw [← Subtype.coe_lt_coe]; norm_num
  have h1 : ½ < (1 : I) := by rw [← Subtype.coe_lt_coe]; norm_num
  have hbetween : ∀ θ, min (H (θ, FramedLink.band 0)) (H (θ, FramedLink.band 1)) < H (θ, ½) ∧
      H (θ, ½) < max (H (θ, FramedLink.band 0)) (H (θ, FramedLink.band 1)) := by
    intro θ
    have hh : H (θ, ½) = H (θ, FramedLink.band ½) := by rw [band_half]
    rw [hh]
    rcases (hc θ).strictMono_of_inj_boundedOrder' (hinj θ) with hm | hm
    · exact ⟨lt_of_le_of_lt (min_le_left _ _) (hm h0), lt_of_lt_of_le (hm h1) (le_max_right _ _)⟩
    · exact ⟨lt_of_le_of_lt (min_le_right _ _) (hm h1), lt_of_lt_of_le (hm h0) (le_max_left _ _)⟩
  have hΨ : Continuous fun p : Circle × Circle =>
      (H (p.1, FramedLink.band 0), H (p.1, FramedLink.band 1), H (p.2, ½)) :=
    (hHc.comp (continuous_fst.prodMk continuous_const)).prodMk
      ((hHc.comp (continuous_fst.prodMk continuous_const)).prodMk
        (hHc.comp (continuous_snd.prodMk continuous_const)))
  have hO : IsOpen {q : ℝ × ℝ × ℝ | min q.1 q.2.1 < q.2.2 ∧ q.2.2 < max q.1 q.2.1} :=
    (isOpen_lt (continuous_fst.min (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd)).inter
      (isOpen_lt (continuous_snd.comp continuous_snd)
        (continuous_fst.max (continuous_fst.comp continuous_snd)))
  have hn := (hO.preimage hΨ).mem_nhds (x := (θ, θ)) (hbetween θ)
  rw [nhds_prod_eq] at hn
  obtain ⟨U, hU, hUU⟩ := Filter.mem_prod_self_iff.1 hn
  refine ⟨U, hU, fun θ₁ hθ₁ θ₂ hθ₂ heq => ?_⟩
  have hq : min (H (θ₁, FramedLink.band 0)) (H (θ₁, FramedLink.band 1)) < H (θ₂, ½) ∧
      H (θ₂, ½) < max (H (θ₁, FramedLink.band 0)) (H (θ₁, FramedLink.band 1)) :=
    hUU (mk_mem_prod hθ₁ hθ₂)
  obtain ⟨hlo, hhi⟩ := hq
  have hx : ∃ s : I, H (θ₁, FramedLink.band s) = H (θ₂, ½) := by
    rcases le_total (H (θ₁, FramedLink.band 0)) (H (θ₁, FramedLink.band 1)) with h | h
    · rw [min_eq_left h] at hlo
      rw [max_eq_right h] at hhi
      exact intermediate_value_univ 0 1 (hc θ₁) ⟨hlo.le, hhi.le⟩
    · rw [min_eq_right h] at hlo
      rw [max_eq_left h] at hhi
      exact intermediate_value_univ 1 0 (hc θ₁) ⟨hlo.le, hhi.le⟩
  obtain ⟨s, hs⟩ := hx
  have h2 : L.toFun k (θ₁, FramedLink.band s, ½) = L.toFun k (θ₂, ½, ½) :=
    Prod.ext ((hv θ₁ s).trans heq) (Subtype.ext hs)
  obtain ⟨-, h3⟩ := Prod.mk.inj
    (@L.injective (k, θ₁, FramedLink.band s, ½) (k, θ₂, ½, ½) h2)
  exact (Prod.mk.inj h3).1

theorem core_locallyInjective {L : FramedLink (F × 𝕀)} (hL : SurfaceFramedLink.IsVertical L)
    (k : L.ι) (θ : Circle) : ∃ U ∈ 𝓝 θ, InjOn (SurfaceFramedLink.core L k) U :=
  exists_nhds_injOn_of_vertical L k (hL k) θ

end SimpleDiagramCheck.VerticalImmersion
