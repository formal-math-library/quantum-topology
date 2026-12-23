import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Closed manifolds from two fillings

Maps of two fillings of one surface into a closed manifold that agree in germs along the surface,
meet only there and cover it are a diffeomorphism of the glued bordism. Spherical shells are read
in space through exponential polar coordinates.

## Main definitions

* `Canon.Neck.polarMap`

## Main results

* `Canon.Bordism.exists_diffeomorph_comp_of_closed`
-/

noncomputable section

open Set Function Filter Topology Canon.Manifold
open scoped Manifold ContDiff

namespace Canon

/-- Maps of two fillings into a closed manifold that agree in germs along the surface, meet only
there and cover it give a diffeomorphism of the glued bordism. -/
theorem Bordism.exists_diffeomorph_comp_of_closed {T : ClosedOrientedManifold 2}
    (W : Bordism (ClosedOrientedManifold.empty 2) T)
    (W' : Bordism T (ClosedOrientedManifold.empty 2))
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {f : W.carrier → N} {g : W'.carrier → N}
    (hf : ∀ w ∈ (W.gluing W').away₁, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f w)
    (hg : ∀ w ∈ (W.gluing W').away₂, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ g w)
    {F : T.carrier × ℝ → N}
    (hF : ∀ y, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ F (y, 0))
    (hF₁ : ∀ (y : T.carrier) (s : ℝ), 0 ≤ s → s ≤ 1 / 16 →
      f (W.outCollar (y, halfLineMk s)) = F (y, -s))
    (hF₂ : ∀ (y : T.carrier) (s : ℝ), 0 ≤ s → s ≤ 1 / 16 →
      g (W'.inCollar (y, halfLineMk s)) = F (y, s))
    (hfi : Injective f) (hgi : Injective g)
    (hfg : ∀ a b, f a = g b → ∃ y, a = W.outCollar (y, 0) ∧ b = W'.inCollar (y, 0))
    (hcover : ∀ x, x ∈ range f ∨ x ∈ range g) :
    ∃ Φ : (W.comp W').carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ N,
      (∀ a, Φ ((W.gluing W').inl a) = f a) ∧ ∀ b, Φ ((W.gluing W').inr b) = g b := by
  set G := W.gluing W'
  have hmk : halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
    halfLineCoord_eq_zero.1 (by simp [halfLineCoord_mk])
  have hcompat : ∀ y, f (W.outCollar (y, 0)) = g (W'.inCollar (y, 0)) := fun y => by
    have h1 := hF₁ y 0 le_rfl (by norm_num)
    have h2 := hF₂ y 0 le_rfl (by norm_num)
    rw [neg_zero, ← h2] at h1
    rwa [hmk] at h1
  set Φ₀ : G.Space → N := G.desc f g hcompat
  have hseam : ∀ p : T.carrier × ℝ, |p.2| < 1 / 16 → Φ₀ (G.seam p) = F p := fun p hp => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hp
    rcases le_total p.2 0 with h | h
    · rw [CollarGluing.seam_of_nonpos _ h]
      exact (hF₁ p.1 (-p.2) (neg_nonneg.2 h) (by linarith)).trans (by rw [neg_neg])
    · rw [CollarGluing.seam_of_nonneg _ h]
      exact hF₂ p.1 p.2 h h2.le
  have hld : IsLocalDiffeomorph (collarModel 2) (𝓡 3) ∞ Φ₀ := by
    intro q
    rcases G.exists_away_or_zero q with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
    · exact (G.isLocalDiffeomorphAt_inl hw).of_comp_right (hf w hw)
    · exact (G.isLocalDiffeomorphAt_inr hw).of_comp_right (hg w hw)
    · refine (G.isLocalDiffeomorph_seam (y, 0)).of_comp_right ((hF y).congr_of_eventuallyEq ?_)
      filter_upwards [(continuous_snd.tendsto (y, (0 : ℝ))).eventually
        (Ioo_mem_nhds (show (-(1 / 16) : ℝ) < 0 by norm_num) (by norm_num : (0 : ℝ) < 1 / 16))]
        with p hp
      exact hseam p (abs_lt.2 hp)
  have hbij : Bijective Φ₀ := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · have key : ∀ a b, f a = g b → G.inl a = G.inr b := fun a b h => by
        obtain ⟨y, rfl, rfl⟩ := hfg a b h
        exact G.inl_collar_zero y
      rcases G.exists_inl_or_inr p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases G.exists_inl_or_inr q with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact congrArg G.inl (hfi h)
      · exact key a b h
      · exact (key b a h.symm).symm
      · exact congrArg G.inr (hgi h)
    · rcases hcover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨G.inl a, rfl⟩
      · exact ⟨G.inr b, rfl⟩
  exact ⟨hld.diffeomorphOfBijective hbij, fun _ => rfl, fun _ => rfl⟩

namespace Neck

/-- Exponential polar coordinates of space. -/
def polarMap (p : UnitSphere 2 × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp p.2 • (p.1 : EuclideanSpace ℝ (Fin 3))

theorem norm_polarMap (p : UnitSphere 2 × ℝ) : ‖polarMap p‖ = Real.exp p.2 := by
  rw [polarMap, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem polarMap_ne_zero (p : UnitSphere 2 × ℝ) : polarMap p ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_polarMap]; exact Real.exp_pos _)

theorem polarMap_injective : Injective polarMap := fun p q h => by
  have hn : p.2 = q.2 := Real.exp_injective (by rw [← norm_polarMap, h, norm_polarMap])
  refine Prod.ext (Subtype.ext ?_) hn
  rw [polarMap, polarMap, hn] at h
  exact smul_right_injective _ (Real.exp_pos _).ne' h

theorem polarMap_log (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
    polarMap (RadialCollar.direction v, Real.log ‖v‖) = v := by
  rw [polarMap, RadialCollar.coe_direction hv, Real.exp_log (norm_pos_iff.2 hv),
    smul_inv_smul₀ (norm_ne_zero_iff.2 hv)]

theorem isLocalDiffeomorph_polarMap :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ polarMap := fun p => by
  set σ : ℝ := 4
  have hshift : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map (id : UnitSphere 2 → UnitSphere 2) fun s : ℝ => s - p.2) p :=
    ((Diffeomorph.refl (𝓡 2) (UnitSphere 2) ∞).isLocalDiffeomorph p.1).prodMap
      ((({ toEquiv := Equiv.subRight p.2
           contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
           contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff } :
         ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)).isLocalDiffeomorph p.2)
  refine (IsLocalDiffeomorphAt.comp _ _ hshift
    (RadialCollar.isLocalDiffeomorph_collarMap (c := 0) (σ := σ) (Real.exp_pos p.2)
      (by norm_num [σ]) _)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto p).eventually (Iio_mem_nhds
    (show p.2 < p.2 + 1 / 16 by norm_num))] with q hq
  have hle : q.2 - p.2 ≤ 1 / 16 := by linarith
  simp only [comp_apply, polarMap, RadialCollar.collarMap, Prod.map, id, zero_add]
  rw [RadialCollar.radius, collarProfile_of_le hle, ← Real.exp_add]
  congr 2
  simp [σ]

theorem direction_polarMap (p : UnitSphere 2 × ℝ) :
    RadialCollar.direction (polarMap p) = p.1 := by
  refine Subtype.ext ?_
  rw [RadialCollar.coe_direction (polarMap_ne_zero p), norm_polarMap, polarMap,
    inv_smul_smul₀ (Real.exp_pos _).ne']

theorem smul_polarMap (k : ℝ) (p : UnitSphere 2 × ℝ) :
    Real.exp k • polarMap p = polarMap (p.1, p.2 + k) := by
  simp [polarMap, smul_smul, Real.exp_add, mul_comm]

theorem neg_polarMap (p : UnitSphere 2 × ℝ) : -polarMap p = polarMap (-p.1, p.2) := by
  rw [polarMap, polarMap, coe_neg_sphere, smul_neg]

/-- Polar coordinates of a point of space away from the origin. -/
theorem isLocalDiffeomorphAt_polarCoord {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (fun u => (RadialCollar.direction u, Real.log ‖u‖)) v := by
  refine (isLocalDiffeomorph_polarMap _).of_comp ?_ ?_
  · exact (RadialCollar.contMDiffOn_direction.continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hv)).prodMk
      (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hv))
  · refine ((Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph v
      ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hv] with u hu
    exact polarMap_log u hu

end Neck

end Canon

end
