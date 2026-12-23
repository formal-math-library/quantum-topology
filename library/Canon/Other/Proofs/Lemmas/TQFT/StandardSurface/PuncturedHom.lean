import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleClass
import Canon.Other.Proofs.Lemmas.Topology.AxisComplement
import Canon.Other.Proofs.Lemmas.Topology.ExtendHom
import Canon.Other.Proofs.Lemmas.Topology.SmallLoops

/-!
# Homomorphisms on the homology of the punctured standard surface

A homomorphism on the first homology of the standard surface without finitely many points is zero
if it vanishes on a small circle round each of the points, on a circle round each hole and on the
curve across each hole on the negative side of the axis.

## Main results

* `Canon.StandardSurface.hom_eq_zero_of_circles`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real unitInterval
open Path.Homotopic.Quotient (mk)
open Canon.CharacterVariety.HandlebodyDensity Canon.SurfaceWord

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- Homomorphisms of the fundamental group that kill the circles round the holes and the curves
across them on the negative side kill all loops. -/
theorem monoidHom_eq_one_of_circles {H : Type*} [Group H]
    (Ψ : FundamentalGroup (Surface g) (base g) →* H)
    (hx : ∀ k < g, Ψ (upperLoop g k) = 1)
    (hs : ∀ k < g, Ψ (crossing g (false, false) (false, true) k) = 1) : Ψ = 1 := by
  refine hom_ext_loops hx fun k hk => ?_
  have hp : ∀ j ≤ g, Ψ (prefixProd (loops g).x j) = 1 := fun j hj => by
    rw [map_prefixProd]
    induction j with
    | zero => rw [prefixProd_zero]
    | succ i ih =>
      rw [prefixProd_succ, ih (i.le_succ.trans hj), one_mul]
      exact hx i hj
  have hy : ∀ j ≤ g, Ψ (prefixProd (loops g).y j) = 1 := fun j hj => by
    rw [map_prefixProd]
    induction j with
    | zero => rw [prefixProd_zero]
    | succ i ih =>
      rw [prefixProd_succ, ih (i.le_succ.trans hj), one_mul]
      show Ψ (_ * upperLoop g i * _) = 1
      rw [map_mul, map_mul, map_inv, hx i hj, mul_one, mul_inv_cancel]
  have key : crossing g (false, true) (false, false) k =
      (crossing g (true, true) (false, true) k)⁻¹ *
        crossing g (true, true) (true, false) k * crossing g (true, false) (false, false) k := by
    rw [← crossing_mul (false, true) (true, true) (false, false) k,
      ← crossing_mul (true, true) (true, false) (false, false) k, mul_assoc,
      show (crossing g (true, true) (false, true) k)⁻¹ = crossing g (false, true) (true, true) k
        from switch_inv _ _]
  have h1 : Ψ (crossing g (false, true) (false, false) k) = 1 := by
    rw [show crossing g (false, true) (false, false) k =
      (crossing g (false, false) (false, true) k)⁻¹ from (switch_inv _ _).symm, map_inv, hs k hk,
      inv_one]
  rw [key, ← prefixProd_upperLoop, show crossing g (true, false) (false, false) k =
      (prefixProd (loops g).y k)⁻¹ by rw [prefixProd_lowerLoop hk.le, inv_inv],
    map_mul, map_mul, map_inv, hp k hk.le, hy k hk.le, inv_one, one_mul, mul_one] at h1
  show Ψ (arcLoop g k) = 1
  rw [arcLoop, map_inv, h1, inv_one]

/-- A homomorphism on the first homology of the standard surface without finitely many points
that vanishes on small circles round the points, on circles round the holes and on the curves
across them on the negative side of the axis is zero. -/
theorem hom_eq_zero_of_circles {P : Set (Surface g)} (hP : P.Finite) (hb : base g ∉ P)
    {A : Type*} [AddCommGroup A] (d : singularHomology 1 ↥Pᶜ →+ A)
    (hpoint : ∀ p ∈ P, ∃ φ : EuclideanSpace ℝ (Fin 2) → Surface g, IsOpenEmbedding φ ∧ φ 0 = p ∧
      (∀ x, φ x ∈ P → x = 0) ∧ ∃ γ : C(Circle, ↥Pᶜ),
        (∀ w : Circle, (γ w : Surface g) = φ !₂[(w : ℂ).re, (w : ℂ).im]) ∧
          d (loopHomologyClass γ) = 0)
    (hhole : ∀ k < g, ∃ γ : C(Circle, ↥Pᶜ),
      (∀ t : ℝ, incl (γ (Circle.exp (2 * π * t)) : Surface g) =
      !₂[3 * ((k : ℝ) + 1) + Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) ∧
        d (loopHomologyClass γ) = 0)
    (hleg : ∀ (k : ℕ) (hk : k < g), ∃ γ : C(Circle, ↥Pᶜ),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : Surface g) = (arcCurve g false hk).toFun t) ∧
        d (loopHomologyClass γ) = 0) : d = 0 := by
  have : LocallyPathConnectedSpace (Surface g) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hU : IsOpen Pᶜ := hP.isClosed.isOpen_compl
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast one_lt_two
  have : PathConnectedSpace ↥Pᶜ := isPathConnected_iff_pathConnectedSpace.1
    (hU.isConnected_iff_isPathConnected.1 ⟨⟨base g, hb⟩, by
      rw [compl_eq_univ_sdiff]
      exact isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2)) hrank isOpen_univ
        isPreconnected_univ hP⟩)
  let x₀ : ↥Pᶜ := ⟨base g, hb⟩
  let ψ : FundamentalGroup ↥Pᶜ x₀ →* Multiplicative A :=
    { toFun := fun a => Multiplicative.ofAdd (d (hurewiczHom x₀ (abelianizedClass a)))
      map_one' := by
        rw [show abelianizedClass (1 : FundamentalGroup ↥Pᶜ x₀) = 0 from
          congrArg Additive.ofMul (map_one _), map_zero, map_zero]
        rfl
      map_mul' := fun a b => by
        rw [Hurewicz.abelianizedClass_mul, map_add, map_add]
        rfl }
  -- the value on a tied loop
  have htie : ∀ (a : ↥Pᶜ) (c : Path x₀ a) (l : Path a a),
      ψ (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) =
        Multiplicative.ofAdd (d (hurewiczHom a (abelianizedClass
          (FundamentalGroup.fromPath (mk l))))) := fun a c l => by
    show Multiplicative.ofAdd (d (hurewiczHom x₀ (abelianizedClass _))) = _
    rw [hurewiczHom_conj]
  -- small loops at a puncture are multiples of its circle
  have hsmall : ∀ p ∈ P, ∃ (φ : EuclideanSpace ℝ (Fin 2) → Surface g), IsOpenEmbedding φ ∧
      φ 0 = p ∧ (∀ x, φ x ∈ P → x = 0) ∧ ∀ (a : ↥Pᶜ) (c : Path x₀ a) (l : Path a a),
        (∀ t, (l t : Surface g) ∈ range φ) →
          ψ (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) = 1 := fun p hp => by
    obtain ⟨φ, hφ, h0, hφP, γ, hγ, hd⟩ := hpoint p hp
    refine ⟨φ, hφ, h0, hφP, fun a c l hl => ?_⟩
    let f : C(↥vertAxisCompl, ↥Pᶜ) :=
      ⟨fun x => ⟨φ !₂[x.1 0, x.1 1], fun h => x.2 (by
        have := hφP _ h
        exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) this,
          by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) this⟩)⟩,
        (hφ.continuous.comp (by fun_prop)).subtype_mk _⟩
    choose q hq using hl
    have hqc : Continuous q := hφ.isInducing.continuous_iff.2 <| by
      rw [show φ ∘ q = fun t => (l t : Surface g) from funext hq]
      fun_prop
    let lift : I → ↥vertAxisCompl := fun t => ⟨!₂[q t 0, q t 1, 0], fun h => (l t).2 (by
      rw [← hq t, show q t = 0 by
        ext i; fin_cases i
        exacts [by simpa using h.1, by simpa using h.2], h0]
      exact hp)⟩
    have hlift : Continuous lift :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop)).subtype_mk _
    have hfl : ∀ t, f (lift t) = l t := fun t => Subtype.ext (by
      show φ _ = _
      rw [← hq t]
      congr 1
      ext i; fin_cases i <;> simp [lift])
    have h01 : lift 1 = lift 0 := Subtype.ext (by
      have e : q 1 = q 0 := hφ.injective (by rw [hq, hq, l.source, l.target])
      simp [lift, e])
    let L : Path (lift 0) (lift 0) := ⟨⟨lift, hlift⟩, rfl, h01⟩
    obtain ⟨n, hn⟩ := exists_eq_zsmul_vertAxisCircle
      (hurewiczHom (lift 0) (abelianizedClass (FundamentalGroup.fromPath (mk L))))
    have key := congrArg (singularHomologyMap 1 f) hn
    rw [singularHomologyMap_hurewiczHom_loop, map_zsmul,
      singularHomologyMap_loopHomologyClass,
      show f.comp vertAxisCircle = γ from ContinuousMap.ext fun w => Subtype.ext (by
        show φ _ = _
        rw [hγ]
        congr 1)] at key
    have e : ∀ {b b' : ↥Pᶜ} (Q : Path b b) (Q' : Path b' b'), b = b' → (∀ t, Q t = Q' t) →
        hurewiczHom b (abelianizedClass (FundamentalGroup.fromPath (mk Q))) =
          hurewiczHom b' (abelianizedClass (FundamentalGroup.fromPath (mk Q'))) := by
      rintro b _ Q Q' rfl hQ
      rw [Path.ext (funext hQ)]
    rw [htie, ← e (L.map f.continuous) l ((hfl 0).trans l.source) hfl, key, map_zsmul, hd,
      smul_zero]
    rfl
  obtain ⟨Ψ, hΨ⟩ := exists_perm_extending ψ hU (fun p hp V hV => by
    obtain ⟨φ, hφ, h0, hφP, -⟩ := hsmall p (not_not.1 hp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (hφ.continuous.continuousAt.preimage_mem_nhds (h0 ▸ hV))
    refine ⟨φ '' ball 0 r, hφ.isOpenMap _ isOpen_ball, ⟨0, mem_ball_self hr, h0⟩,
      image_subset_iff.2 hball, ?_⟩
    rw [IsInducing.subtypeVal.isPathConnected_iff, image_preimage_eq_inter_range,
      Subtype.range_coe]
    have hd : φ '' ball 0 r ∩ Pᶜ = φ '' (ball 0 r \ {0}) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, fun h => hy (by
          rw [mem_singleton_iff.1 h, h0]; exact not_not.1 hp)⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun h => hne (hφP x h)⟩
    rw [hd]
    refine ((isOpen_ball.sdiff isClosed_singleton).isConnected_iff_isPathConnected.1
      ⟨?_, isPreconnected_ball_diff_center hrank 0 r⟩).image hφ.continuous
    refine ⟨(r / 2) • EuclideanSpace.single 0 (1 : ℝ), ?_, fun h => ?_⟩
    · simp [norm_smul, abs_of_pos hr]; linarith
    · simp [hr.ne'] at h) fun p => by
    by_cases hp : p ∈ P
    · obtain ⟨φ, hφ, h0, -, hk⟩ := hsmall p hp
      exact ⟨range φ, hφ.isOpen_range.mem_nhds ⟨0, h0⟩, hk⟩
    · obtain ⟨V, hV, hk⟩ :=
        exists_nhds_loops_nullhomotopic (EuclideanSpace ℝ (Fin 2)) hU ⟨p, hp⟩
      refine ⟨Subtype.val '' V, hU.isOpenMap_subtype_val.image_mem_nhds hV, fun a c l hl => ?_⟩
      rw [htie, Path.Homotopic.Quotient.eq.2 (hk a l fun t => by
        obtain ⟨y, hy, e⟩ := hl t
        rwa [← Subtype.val_injective e])]
      rw [show abelianizedClass (FundamentalGroup.fromPath (mk (Path.refl a))) = 0 from
        congrArg Additive.ofMul (map_one _), map_zero, map_zero]
      rfl
  -- the extension kills a curve whose class is killed
  have hkill : ∀ {c : ℝ → Surface g} {a : FundamentalGroup (Surface g) (base g)},
      LoopRepresents c a → ∀ γ : C(Circle, ↥Pᶜ),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : Surface g) = c t) → d (loopHomologyClass γ) = 0 →
          Ψ a = 1 := by
    intro c a ha γ hγ hd
    let l : Path (γ 1) (γ 1) := Path.map Canon.circlePath γ.continuous
    let w : Path x₀ (γ 1) := PathConnectedSpace.somePath _ _
    have hval := hΨ (FundamentalGroup.fromPath (mk ((w.trans l).trans w.symm)))
    rw [htie, show hurewiczHom (γ 1) (abelianizedClass (FundamentalGroup.fromPath (mk l))) =
      loopHomologyClass γ from rfl, hd, ofAdd_zero, inv_one, Equiv.mulRight_one] at hval
    have hc0 : c 0 = (γ 1 : Surface g) := by rw [← hγ 0]; simp
    have hrep : LoopRepresents c (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Pᶜ, Surface g)) x₀
        (FundamentalGroup.fromPath (mk ((w.trans l).trans w.symm)))) := by
      refine ⟨(l.map continuous_subtype_val).cast hc0 hc0,
        (w.map continuous_subtype_val).cast rfl hc0, fun t => hγ t, ?_⟩
      refine congrArg (fun q => FundamentalGroup.fromPath (mk q)) (Path.ext (funext fun t => ?_))
      simp only [Path.map_coe, Path.trans_apply, Path.cast_coe, comp_apply]
      split_ifs <;> rfl
    obtain ⟨b, rfl⟩ := isConj_iff.1 (hrep.isConj ha)
    rw [map_mul, map_mul, hval, map_inv]
    exact (congrArg (· * (Ψ b)⁻¹) (mul_one _)).trans (mul_inv_cancel _)
  have hΨ1 : Ψ = 1 := monoidHom_eq_one_of_circles Ψ (fun k hk => by
    obtain ⟨a, ha, hat⟩ := exists_holeCircle hk
    obtain ⟨γ, hγ, hd⟩ := hhole k hk
    have := hkill ha γ (fun t => isEmbedding_incl.injective ((hγ t).trans (hat t).symm)) hd
    rwa [map_inv, inv_eq_one] at this) fun k hk => by
    obtain ⟨γ, hγ, hd⟩ := hleg k hk
    exact hkill (loopRepresents_arcCurve hk false) γ hγ hd
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨a, rfl⟩ := (EulerSpider.bijective_hurewiczHom (x := x₀)).2 z
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass b = a := congrArg Additive.ofMul hb
  have h := hΨ b
  rw [hΨ1, MonoidHom.one_apply] at h
  have h2 : ψ b = 1 := by simpa using congrArg (fun e : Equiv.Perm _ => e 1) h.symm
  exact congrArg Multiplicative.toAdd h2

end Canon.StandardSurface

end
