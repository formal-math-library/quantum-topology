/-
A band whose twist acts as the twist of the first curve of the model.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryMarking
import Canon.Lemmas.StableMappingClass.NonseparatingCurve.AnnulusModel
import Canon.Lemmas.StableMappingClass.NonseparatingCurve.CollarBasis
import Canon.Lemmas.StableMappingClass.NonseparatingCurve.CollarRetraction
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.BaseBand

/-!
# Existence of the band of the first curve

A surface of positive genus with one boundary circle has, at each point of the boundary, a
marking in which the boundary is the surface word and the twist along some band is the twist
about the first curve of the model.  The band is that of an annulus whose complement is a piece
with three boundary circles; in the basis given by van Kampen's theorem for a collar the twist
fixes the piece and multiplies the crossing loop by the inverse of one side.

## Main results

* `StableMappingClass.exists_baseBand`: the marking and the band.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval commutatorElement

namespace StableMappingClass

open StableMappingClass.Torelli (HandleFree)

open FundamentalGroup VanKampen BirmanCraggs
open Surface (diffeoGroup surfaceRelator IsOfType)
open Surface.Johnson (genA genB expo)

/-- A circle run backwards gives the inverse class. -/
private theorem circleLoop_comp_inv {X : Type*} [TopologicalSpace X] (γ : C(Circle, X)) {x : X}
    (h : γ 1 = x) (h' : γ.comp ⟨fun z : Circle => z⁻¹, continuous_inv⟩ 1 = x) :
    fromPath (Path.Homotopic.Quotient.mk ((circleLoop
      (γ.comp ⟨fun z : Circle => z⁻¹, continuous_inv⟩)).cast h'.symm h'.symm)) =
      (fromPath (Path.Homotopic.Quotient.mk ((circleLoop γ).cast h.symm h.symm)))⁻¹ := by
  rw [FundamentalGroup.inv_def]
  refine Eq.trans (congrArg (fun p => Path.Homotopic.Quotient.mk p) (Path.ext (funext fun t => ?_)))
    (Path.Homotopic.Quotient.mk_symm _)
  show γ (Circle.exp (2 * Real.pi * t))⁻¹ = γ (Circle.exp (2 * Real.pi * (1 - t : ℝ)))
  rw [mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]

/-- Homomorphisms to a commutative group kill the surface word. -/
private theorem map_surfaceRelator_eq_one {g : ℕ} {A : Type*} [CommGroup A]
    (F : FreeGroup (Fin g ⊕ Fin g) →* A) : F (surfaceRelator g) = 1 := by
  rw [surfaceRelator, map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, rfl⟩ : ∃ i : Fin g, F (FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
      (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹) = x := by
    simpa [List.mem_ofFn] using hx
  simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]

/-- The circle run once. -/
private def turn : Path (1 : Circle) 1 :=
  (circleLoop (ContinuousMap.id Circle)).cast rfl rfl

/-- The sheared vertical path of the cylinder is the reversed circle at the top and then the
vertical path. -/
private theorem homotopic_shear (p : Path ((1 : Circle), (1 : ℝ)) ((1 : Circle), (-1 : ℝ)))
    (hp : ∀ t, (p t).1 = Circle.exp (2 * Real.pi * Canon.Band.step (linePath 1 (-1) t))) :
    p.Homotopic ((levelPath 1 turn).symm.trans
      (vertPath 1 1 (-1))) := by
  refine homotopic_of_map_fst _ _ ?_
  let E : C(ℝ, Circle) := ⟨fun s => Circle.exp (2 * Real.pi * s), by fun_prop⟩
  have h1 : Canon.Band.step 1 = 1 := by
    rw [Canon.Band.step, Real.smoothTransition.one_of_one_le (by norm_num)]
  have h0 : Canon.Band.step (-1) = 0 := by
    rw [Canon.Band.step, Real.smoothTransition.zero_of_nonpos (by norm_num)]
  let ρ : Path (1 : ℝ) 0 :=
    { toFun := fun t => Canon.Band.step (linePath 1 (-1) t)
      continuous_toFun := Canon.Band.contDiff_step.continuous.comp (map_continuous _)
      source' := by simp [h1]
      target' := by simp [h0] }
  refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_)
    ((SimplyConnectedSpace.paths_homotopic ρ ((linePath 1 0).trans (Path.refl 0))).map E)
  · exact hp t
  · show ((((levelPath 1 turn).symm.trans
      (vertPath 1 1 (-1)))) t).1 = Circle.exp (2 * Real.pi * ((linePath 1 0).trans (Path.refl 0)) t)
    erw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · show Circle.exp (2 * Real.pi * (1 - 2 * (t : ℝ))) = _
      refine congrArg (fun s => Circle.exp (2 * Real.pi * s)) ?_
      rw [linePath_apply]
      ring
    · show (1 : Circle) = _
      simp

/-- Turning a band by half a turn gives a band. -/
private theorem isAnnularBand_comp_neg {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {β : ℝ × ℝ → M}
    (hb : Canon.IsAnnularBand (𝓡∂ 2) β) : Canon.IsAnnularBand (𝓡∂ 2) fun q => β (-q) := by
  have hn : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => -q :=
    contDiff_neg.contMDiff
  refine ⟨hb.contMDiff.comp hn, fun x s => ?_, fun p q h => ?_, fun q => ?_⟩
  · have h := hb.periodic (-x - 1) (-s)
    rw [sub_add_cancel] at h
    simp only [Prod.neg_mk, neg_add]
    rw [← sub_eq_add_neg, ← h]
  · obtain ⟨h₂, m, h₁⟩ := hb.injective_mod _ _ h
    exact ⟨neg_injective h₂, -m, by simp only [Prod.fst_neg] at h₁; push_cast; linarith⟩
  · show Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (β ∘ fun q : ℝ × ℝ => -q) q)
    rw [mfderiv_comp q (hb.contMDiff.mdifferentiableAt (by simp))
      (hn.mdifferentiableAt (by simp))]
    refine (hb.bijective_mfderiv _).comp ?_
    rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id]
    exact neg_involutive.bijective

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The band of the first curve.**  At each point of the boundary there are a marking, in which
the boundary is the surface word, and a band whose twist is that about the first curve. -/
theorem exists_baseBand (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} [NeZero g]
    (hS : IsOfType S g 1 0) {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (μ : FundamentalGroup S x₀ ≃* HandleFree g) (c : C(Circle, S)) (hc : c 1 = x₀),
      Injective c ∧ range c = (𝓡∂ 2).boundary S ∧
      μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
        surfaceRelator g ∧ Nonempty (BaseBand o hx₀ μ) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = 1 + k := ⟨g - 1, by have := NeZero.pos g; omega⟩
  obtain ⟨W, _, L, j, i₁, i₀, d, hW, hL, hj, hcov, hmem, hi, hd, hdr, hLb, hnp, e, he, hesm,
    hebij⟩ := exists_annulus_complement o hS
  have : CompactSpace W := hW.compactSpace
  have : PathConnectedSpace W := hW.pathConnectedSpace
  have heinj : Injective e := fun p q hpq => by
    obtain ⟨z, t⟩ := p
    obtain ⟨w, u⟩ := q
    rw [he, he] at hpq
    have h := hL hpq
    exact Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (by
      have := congrArg (fun p => ((p.2 : Icc (0 : ℝ) 1) : ℝ)) h
      simpa using this))
  obtain ⟨κ, β, f, hσc, hσm, hσI, hσmid, hβ, hb, htw, hfe, hfo⟩ :=
    exists_annulusBand o heinj hesm hebij
  let ψ : ℝ → Icc (0 : ℝ) 1 := fun v =>
    ⟨1 / 3 + κ v / 3, third_mem_Icc ⟨κ v, Ioo_subset_Icc_self (hσI v)⟩⟩
  have hψc : Continuous ψ := ((continuous_const.add (hσc.div_const 3))).subtype_mk _
  have hψm : StrictMono ψ := fun a b hab => by
    show (1 : ℝ) / 3 + κ a / 3 < 1 / 3 + κ b / 3
    linarith [hσm hab]
  have hψI : ∀ v, (ψ v : ℝ) ∈ Ioo (0 : ℝ) 1 := fun v => by
    show 1 / 3 + κ v / 3 ∈ Ioo (0 : ℝ) 1
    constructor <;> linarith [(hσI v).1, (hσI v).2]
  have hψ₀ : (ψ 0 : ℝ) = 1 / 2 := by
    show 1 / 3 + κ 0 / 3 = 1 / 2
    rw [hσmid 0 ⟨by norm_num, by norm_num⟩]
    norm_num
  let Φ : Circle × ℝ → S := fun z => L (z.1, ψ z.2)
  have hΦ : Topology.IsOpenEmbedding Φ := isOpenEmbedding_collar hL hcov hmem hψc hψm hψI
  have hβΦ : ∀ q : ℝ × ℝ, β q = Φ (Circle.exp (2 * Real.pi * q.1), q.2) := fun q => by
    rw [hβ, he]
    refine congrArg L (Prod.ext rfl (Subtype.ext ?_))
    show (1 : ℝ) / 3 + (projIcc 0 1 zero_le_one (κ q.2) : ℝ) / 3 = 1 / 3 + κ q.2 / 3
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (hσI q.2))]
  obtain ⟨U, hcut⟩ : ∃ U : Set S, Uᶜ = Φ '' {z : Circle × ℝ | z.2 = 0} := ⟨_, compl_compl _⟩
  obtain ⟨hU, hUc, ip, im, jU, r, hip, him, hjU, hrj, hrp, hrm, hjr, hpaths⟩ :=
    exists_retraction hL hj hcov hmem hi hψm hψI hψ₀ U hcut
  obtain ⟨z₀, rfl⟩ : ∃ z₀, (jU (d z₀) : S) = x₀ := by
    obtain ⟨z, hz⟩ := hdr.symm ▸ hx₀
    exact ⟨z, (hjU _).trans hz⟩
  let δ : C(Circle, W) := d.comp ⟨fun z => z₀ * z, continuous_const.mul continuous_id⟩
  have hiδ : Injective δ := hd.comp (mul_right_injective z₀)
  have hδr : range δ = range d :=
    (mul_left_surjective z₀).range_comp d
  have hδ₁ : d z₀ = δ 1 := congrArg d (mul_one z₀).symm
  revert hx₀
  rw [hδ₁]
  intro hx₀
  -- the boundary circle
  let ι₀ : C(U, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let c₀ : C(Circle, S) := ι₀.comp (jU.comp δ)
  have hc₀ : ∀ z, c₀ z = j (δ z) := fun z => hjU _
  have hc₀i : Injective c₀ := fun a b h => hiδ (hj ((hc₀ a).symm.trans (h.trans (hc₀ b))))
  have hc₀r : range c₀ = (𝓡∂ 2).boundary S := by
    rw [← hdr, show (c₀ : Circle → S) = j ∘ δ from funext hc₀, range_comp, range_comp, hδr]
  have hab : ∀ Ψ : FundamentalGroup S (jU (δ 1) : S) →* Multiplicative ℤ,
      Ψ (FundamentalGroup.map ι₀ (jU (δ 1)) (mapOfEq jU rfl (circleClass δ))) = 1 := fun Ψ => by
    obtain ⟨μ₀, hμ₀⟩ := exists_marking_circleClass hS c₀ hc₀i fun z => hc₀r ▸ mem_range_self z
    have h : FundamentalGroup.map ι₀ (jU (δ 1)) (mapOfEq jU rfl (circleClass δ)) =
        μ₀.symm (surfaceRelator (1 + k)) := by
      rw [← hμ₀, μ₀.symm_apply_apply, mapOfEq_rfl_apply]
      rfl
    rw [h]
    exact map_surfaceRelator_eq_one (Ψ.comp μ₀.symm.toMonoidHom)
  obtain ⟨δp, δm, hδpm⟩ := hpaths (δ 1)
  have hdisj : ∀ {a : C(Circle, W)} {p : Icc (0 : ℝ) 1}, (∀ z, j (a z) = L (z, p)) →
      Disjoint (range a) (range δ) := fun {a p} ha => disjoint_left.2 fun w ⟨z, hz⟩ ⟨y, hy⟩ =>
    disjoint_left.1 hLb ⟨(z, p), (ha z).symm⟩
      (hdr ▸ ⟨z₀ * y, congrArg j (hy.trans hz.symm)⟩)
  have hinj : ∀ {a : C(Circle, W)} {p : Icc (0 : ℝ) 1}, (∀ z, j (a z) = L (z, p)) →
      Injective a := fun {a p} ha x y h =>
    (Prod.ext_iff.1 (hL ((ha x).symm.trans ((congrArg j h).trans (ha y))))).1
  obtain ⟨θ, d₀, d₁, q, ε, η, hθa, hθb, hθl, hθr⟩ := exists_mulEquiv_handle hΦ hU hUc
    hcut ip im hip him jU r hrj hW δ (hjr (δ 1))
    (by rw [hrp]; exact hinj fun z => (hi z).1) (by rw [hrm]; exact hinj fun z => (hi z).2) hiδ
    (fun z => by
      refine ⟨?_, ?_, (hnp _).2.2⟩
      · exact DFunLike.congr_fun hrp z ▸ (hnp z).1
      · exact DFunLike.congr_fun hrm z ▸ (hnp z).2.1)
    (by
      rw [hrp, hrm, disjoint_left]
      rintro w ⟨z, rfl⟩ ⟨y, hy⟩
      have h := congrArg j hy
      rw [(hi y).2, (hi z).1] at h
      have h2 := congrArg (fun p => ((p.2 : Icc (0 : ℝ) 1) : ℝ)) (hL h)
      exact zero_ne_one (α := ℝ) h2)
    (by rw [hrp]; exact hdisj fun z => (hi z).1) (by rw [hrm]; exact hdisj fun z => (hi z).2)
    δp δm hab
  set ι : FundamentalGroup U (jU (δ 1)) →* FundamentalGroup S (jU (δ 1) : S) :=
    FundamentalGroup.map ι₀ (jU (δ 1)) with hι
  set v := fromPath (Path.Homotopic.Quotient.mk (crossLoop hΦ.continuous ip im hip him δp δm))
    with hv
  set cp := pushHom ip δp (circleClass (ContinuousMap.id Circle)) with hcp
  have hcp' : cp = fromPath (Path.Homotopic.Quotient.mk
      ((δp.trans (turn.map ip.continuous)).trans δp.symm)) := pushHom_mk ip δp turn
  -- the twist off the inner collar
  let G : Set S := range j ∪ L '' {p | p.2 ≤ ψ (-1) ∨ ψ 1 ≤ p.2}
  have hfG : ∀ x ∈ G, (f : S ≃ₜ S) x = x := by
    intro x hx
    by_cases hxe : x ∈ range e
    swap; · exact hfo x hxe
    obtain ⟨⟨z, t⟩, rfl⟩ := hxe
    have ht : (t : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (t : ℝ) := by
      rw [he] at hx
      rcases hx with hx | ⟨p, hp, hpe⟩
      · rcases (hmem _).1 hx with h | h
        · linarith [t.2.1, show (1 : ℝ) / 3 + (t : ℝ) / 3 = 0 from h]
        · linarith [t.2.2, show (1 : ℝ) / 3 + (t : ℝ) / 3 = 1 from h]
      · rw [hL hpe] at hp
        rcases hp with hp | hp
        · have h : (1 : ℝ) / 3 + t / 3 ≤ 1 / 3 + κ (-1) / 3 := hp
          have := hσm (show (-1 : ℝ) < -(1 / 2) by norm_num)
          rw [hσmid _ ⟨le_rfl, by norm_num⟩] at this
          exact Or.inl (by linarith)
        · have h : (1 : ℝ) / 3 + κ 1 / 3 ≤ 1 / 3 + t / 3 := hp
          have := hσm (show (1 / 2 : ℝ) < 1 by norm_num)
          rw [hσmid _ ⟨by norm_num, le_rfl⟩] at this
          exact Or.inr (by linarith)
    rw [hfe, Surface.AnnulusTwist.twist_apply]
    refine congrArg e (Prod.ext ?_ rfl)
    rcases ht with ht | ht
    · rw [Surface.AnnulusTwist.profile_of_le ht]; simp
    · rw [Surface.AnnulusTwist.profile_of_ge ht]; simp
  let F : C(S, S) := ((f : S ≃ₜ S) : C(S, S))
  have hF : F (jU (δ 1) : S) = (jU (δ 1) : S) := f.2.1.2 _ hx₀
  have hfι : ∀ p, mapOfEq F hF (ι p) = ι p := fun p => by
    have e : mapOfEq (jU.comp r) _ p = p :=
      DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel (hjr (δ 1))
        (congrArg jU (DFunLike.congr_fun hrj (δ 1)))) p
    rw [← e]
    induction p using Path.Homotopic.Quotient.ind with | mk a => ?_
    simp only [mapOfEq_apply, hι, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg (fun p => Path.Homotopic.Quotient.mk p) (Path.ext (funext fun t =>
      hfG _ (Or.inl ⟨r (a t), (hjU _).symm⟩)))
  have hfv : mapOfEq F hF v = v * (ι cp)⁻¹ := by
    let ℓ := (levelPath 1 turn).map hΦ.continuous
    let V := ((vertPath (1 : Circle) 1 (-1)).map hΦ.continuous).cast (hip 1) (him 1)
    let Ap := δp.map continuous_subtype_val
    let Am := (δm.map continuous_subtype_val).symm
    have hl : Ap.trans ((ℓ.cast (hip 1) (hip 1)).trans Ap.symm) =
        Ap.trans ((turn.map ip.continuous).map
          continuous_subtype_val |>.trans Ap.symm) :=
      congrArg (fun p => Ap.trans (Path.trans p Ap.symm))
        (Path.ext (funext fun t => (hip _).symm))
    have hιcp : ι cp = fromPath (Path.Homotopic.Quotient.mk
        (Ap.trans ((ℓ.cast (hip 1) (hip 1)).trans Ap.symm))) := by
      rw [hcp', hι,
        FundamentalGroup.map_apply, ← Path.Homotopic.Quotient.mk_map, hl, Path.map_trans,
        Path.map_trans, ← Path.map_symm]
      simp only [Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.trans_assoc _ _ _
    let p : Path ((1 : Circle), (1 : ℝ)) ((1 : Circle), (-1 : ℝ)) :=
      { toFun := fun t =>
          (Circle.exp (2 * Real.pi * Canon.Band.step (linePath 1 (-1) t)), linePath 1 (-1) t)
        continuous_toFun := (Continuous.comp (by fun_prop) (continuous_const.mul
          (Canon.Band.contDiff_step.continuous.comp (map_continuous _)))).prodMk (map_continuous _)
        source' := by
          rw [Path.source, Canon.Band.step, Real.smoothTransition.one_of_one_le (by norm_num),
            mul_one, Circle.exp_two_pi]
        target' := by
          rw [Path.target, Canon.Band.step, Real.smoothTransition.zero_of_nonpos (by norm_num),
            mul_zero, Circle.exp_zero] }
    have hstep : ∀ s : ℝ, (f : S ≃ₜ S) (Φ (1, s)) =
        Φ (Circle.exp (2 * Real.pi * Canon.Band.step s), s) := fun s => by
      have h := htw (β (0, s))
      rw [Canon.Band.twist_apply hb, hβΦ, hβΦ] at h
      simpa [Canon.Band.shear] using h
    have hpt : ((p.map hΦ.continuous).cast (hip 1) (him 1)).Homotopic
        ((ℓ.cast (hip 1) (hip 1)).symm.trans V) := by
      refine Path.Homotopic.of_forall_eq ?_ ?_
        ((homotopic_shear p fun t => rfl).map ⟨Φ, hΦ.continuous⟩)
      · exact fun t => rfl
      intro t
      simp only [ℓ, V, Path.map_coe, ContinuousMap.coe_mk, comp_apply, Path.trans_apply,
        Path.cast_coe, Path.symm_apply]
      split_ifs <;> rfl
    have hfV : mapOfEq F hF v = fromPath (Path.Homotopic.Quotient.mk
        (Ap.trans (((p.map hΦ.continuous).cast (hip 1) (him 1)).trans Am))) := by
      rw [hv, mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      refine congrArg (fun p => Path.Homotopic.Quotient.mk p) (Path.ext (funext fun t => ?_))
      simp only [Path.cast_coe, Path.map_coe, comp_apply, crossLoop, Path.trans_apply]
      split_ifs
      · exact hfG _ (hδpm _).1
      · exact hstep _
      · exact hfG _ (hδpm _).2
    have hvV : v = fromPath (Path.Homotopic.Quotient.mk (Ap.trans (V.trans Am))) := rfl
    rw [hfV, hvV, hιcp, mul_def, inv_def]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hpt]
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm, Path.symm_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm
        (Path.Homotopic.Quotient.mk Ap)), Path.Homotopic.Quotient.refl_trans]
  -- the marking
  let μ : FundamentalGroup S (jU (δ 1) : S) ≃* HandleFree (1 + k) :=
    (MulAut.conj (ι q)).trans θ.symm
  have hμ : ∀ y, μ y = θ.symm (ι q * y * (ι q)⁻¹) := fun y => rfl
  have hμ₀ : μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c₀).cast rfl rfl))) =
      surfaceRelator (1 + k) ^ (η : ℤ) := by
    have hee : (η : ℤ) * η = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hbd : fromPath (Path.Homotopic.Quotient.mk ((circleLoop c₀).cast rfl rfl)) =
        ι (mapOfEq jU rfl (circleClass δ)) := by
      rw [mapOfEq_rfl_apply]
      rfl
    rw [hμ, hbd, θ.symm_apply_eq, map_zpow, hθr, conj_zpow, ← zpow_mul, hee, zpow_one]
  have hact : markedAction hx₀ μ (QuotientGroup.mk f) = baseTwist (1 + k) ^ (ε : ℤ) := by
    obtain ⟨hA, hB, hu⟩ := firstTwist_apply k
    refine MulEquiv.ext fun a => ?_
    obtain ⟨y, rfl⟩ := μ.surjective a
    rw [markedAction_mk_apply]
    suffices h : ∀ a, θ.symm (mapOfEq F hF (θ a)) = (baseTwist (1 + k) ^ (ε : ℤ)) a by
      rw [hμ, hμ, ← h, θ.apply_symm_apply]
      refine congrArg θ.symm ?_
      rw [map_mul (mapOfEq F hF), map_mul (mapOfEq F hF), map_inv (mapOfEq F hF), hfι]
    have hval : (baseTwist (1 + k) ^ (ε : ℤ)) (genA (Fin.castAdd k 0)) = genA (Fin.castAdd k 0) ∧
        (baseTwist (1 + k) ^ (ε : ℤ)) (genB (Fin.castAdd k 0)) =
          genB (Fin.castAdd k 0) * genA (Fin.castAdd k 0) ^ (-(ε : ℤ)) ∧
        ∀ u, (baseTwist (1 + k) ^ (ε : ℤ)) (lastHandles 1 k u) = lastHandles 1 k u := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨hA, by rw [Units.val_one, zpow_one, zpow_neg_one]; exact hB, hu⟩
      · simp only [Units.val_neg, Units.val_one, zpow_neg_one, neg_neg, zpow_one]
        refine ⟨(MulEquiv.symm_apply_eq _).2 hA.symm, (MulEquiv.symm_apply_eq _).2 ?_,
          fun u => (MulEquiv.symm_apply_eq _).2 (hu u).symm⟩
        rw [map_mul]
        exact (congrArg₂ (· * ·) hB hA).trans (inv_mul_cancel_right _ _) |>.symm
    intro a
    induction a using FreeGroup.induction_on with
    | C1 =>
      exact (congrArg θ.symm ((congrArg (mapOfEq F hF) (map_one θ)).trans (map_one _))).trans
        ((map_one θ.symm).trans (map_one _).symm)
    | of x =>
      rcases x with x | x <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) x
      · rw [Subsingleton.elim i 0]
        change θ.symm (mapOfEq F hF (θ (genA _))) = _
        refine Eq.trans ?_ hval.1.symm
        rw [θ.symm_apply_eq, hθa]
        simp only [map_mul, map_inv, map_zpow, hfι]
      · obtain ⟨p, hp⟩ := hθl (FreeGroup.of (Sum.inl i))
        have h := hval.2.2 (FreeGroup.of (Sum.inl i))
        simp only [lastHandles, FreeGroup.map.of, Sum.map_inl] at hp h
        rw [h, θ.symm_apply_eq, hp, hfι]
      · rw [Subsingleton.elim i 0]
        change θ.symm (mapOfEq F hF (θ (genB _))) = _
        refine Eq.trans ?_ hval.2.1.symm
        rw [θ.symm_apply_eq, map_mul, map_zpow θ, hθa, hθb, map_mul, map_mul, map_inv, hfι, hfι,
          hfv, conj_zpow, ← zpow_mul, mul_neg,
          show (ε : ℤ) * ε = 1 by rw [← Units.val_mul, Int.units_mul_self, Units.val_one],
          zpow_neg_one]
        group
      · obtain ⟨p, hp⟩ := hθl (FreeGroup.of (Sum.inr i))
        have h := hval.2.2 (FreeGroup.of (Sum.inr i))
        simp only [lastHandles, FreeGroup.map.of, Sum.map_inr] at hp h
        rw [h, θ.symm_apply_eq, hp, hfι]
    | inv_of x hx => rw [map_inv, map_inv, map_inv, map_inv, hx]
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  -- the twist, with its sense
  let f' : diffeoGroup o (∅ : Set S) := f ^ (ε : ℤ)
  have hf' : markedAction hx₀ μ (QuotientGroup.mk f') = baseTwist (1 + k) := by
    rw [QuotientGroup.mk_zpow, map_zpow, hact, ← zpow_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, zpow_one]
  have htw' : ∀ z, (f' : S ≃ₜ S) z = Canon.Band.twist β (ε : ℤ) z := fun z => by
    rcases Int.units_eq_one_or ε with h | h
    · simpa [f', h] using htw z
    · refine (f : S ≃ₜ S).injective ?_
      rw [htw (Canon.Band.twist β _ z), ← Canon.Band.twist_add hb]
      simp [f', h, Canon.Band.twist_zero hb]
  -- the core
  have h00 : β (0, 0) = Φ (1, 0) := by simp [hβΦ]
  let V₀ := ((vertPath (1 : Circle) 1 0).map hΦ.continuous).cast (hip 1) h00
  let p₀ := (δp.map continuous_subtype_val).trans V₀
  let l₀ : Path (β (0, 0)) (β (0, 0)) :=
    ((levelPath 0 turn).map hΦ.continuous).cast h00 h00
  have hl₀ : ∀ t : I, l₀ t = β ((t : ℝ), 0) := fun t => (hβΦ ((t : ℝ), 0)).symm
  have hcore : fromPath (Path.Homotopic.Quotient.mk ((p₀.trans l₀).trans p₀.symm)) = ι cp := by
    have h : ((V₀.trans l₀).trans V₀.symm).Homotopic
        ((turn.map ip.continuous).map continuous_subtype_val) := by
      let V' := vertPath (1 : Circle) 1 0
      let m := levelPath 0 turn
      have hh : ((V'.trans m).trans V'.symm).Homotopic
          (levelPath 1 turn) := by
        refine homotopic_of_map_fst _ _ ?_
        rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
        show (((Path.refl (1 : Circle)).trans turn).trans
          (Path.refl (1 : Circle)).symm).Homotopic turn
        rw [Path.refl_symm]
        exact ⟨(Path.Homotopy.transRefl _).trans (Path.Homotopy.reflTrans _)⟩
      refine Path.Homotopic.of_forall_eq ?_ ?_ (hh.map ⟨Φ, hΦ.continuous⟩)
      swap; · exact fun t => hip _
      intro t
      simp only [V₀, l₀, V', m, Path.map_coe, ContinuousMap.coe_mk, comp_apply, Path.trans_apply,
        Path.cast_coe, Path.symm_apply]
      split_ifs <;> rfl
    rw [hcp', hι,
      FundamentalGroup.map_apply, ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_trans,
      ← Path.map_symm]
    refine congrArg fromPath ?_
    simp only [p₀, Path.Homotopic.Quotient.mk_trans, Path.trans_symm,
      ← Path.Homotopic.Quotient.eq.2 h, Path.Homotopic.Quotient.trans_assoc]
  have hexpo : expo (μ (ι cp)) = (ε : ℤ) • Finsupp.single (Sum.inl 0) 1 := by
    have hee : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have h : ι cp = (ι d₀)⁻¹ * θ (genA (Fin.castAdd k 0)) ^ (ε : ℤ) * ι d₀ := by
      rw [hθa, conj_zpow, ← zpow_mul, hee, zpow_one]
      group
    rw [hμ, map_mul, map_mul, map_inv, h, map_mul, map_mul, map_inv, map_zpow,
      θ.symm_apply_apply]
    simp only [Surface.Johnson.expo_mul, Surface.Johnson.expo_inv]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [Surface.Johnson.genA] <;> rfl
  -- the path across
  let cr : Path (β (0, 1)) (β (0, -1)) :=
    ((δp.map continuous_subtype_val).symm.trans (δm.map continuous_subtype_val)).cast
      (by rw [hip, hβΦ]; simp; rfl) (by rw [him, hβΦ]; simp; rfl)
  have hcr : ∀ t, cr t ∉ β '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)) := by
    rintro t ⟨⟨u, s⟩, ⟨-, hs⟩, hus⟩
    have hG : cr t ∈ G := by
      simp only [cr, Path.cast_coe, Path.trans_apply]
      split_ifs
      · exact (hδpm _).1
      · exact (hδpm _).2
    rw [← hus, hβΦ] at hG
    rcases hG with hG | ⟨p, hp, hpe⟩
    · rcases (hmem _).1 hG with h | h
      · exact (hψI s).1.ne' h
      · exact (hψI s).2.ne h
    · rw [hL hpe] at hp
      rcases hp with hp | hp
      · exact (hψm (show (-1 : ℝ) < s by linarith [hs.1])).not_ge hp
      · exact (hψm (show s < (1 : ℝ) by linarith [hs.2])).not_ge hp
  -- the boundary circle in its sense, the band in its sense
  obtain ⟨c, hc, hci, hcr', hcμ⟩ : ∃ (c : C(Circle, S)) (hc : c 1 = (jU (δ 1) : S)),
      Injective c ∧ range c = (𝓡∂ 2).boundary S ∧ μ (fromPath (Path.Homotopic.Quotient.mk
        ((circleLoop c).cast hc.symm hc.symm))) = surfaceRelator (1 + k) := by
    rcases Int.units_eq_one_or η with rfl | rfl
    · exact ⟨c₀, rfl, hc₀i, hc₀r, by simpa using hμ₀⟩
    · refine ⟨c₀.comp ⟨fun z : Circle => z⁻¹, continuous_inv⟩, congrArg c₀ inv_one,
        hc₀i.comp inv_injective, ?_, ?_⟩
      · rw [← hc₀r]
        exact (inv_surjective (G := Circle)).range_comp c₀
      · rw [circleLoop_comp_inv c₀ rfl (congrArg c₀ inv_one), map_inv, hμ₀]
        simp
  refine ⟨μ, c, hc, hci, hcr', hcμ, ?_⟩
  rcases Int.units_eq_one_or ε with hε | hε
  · exact ⟨{ band := β, isAnnularBand := hb, sign := ε, twist := f', twist_eq := htw'
             markedAction_twist := hf', path := p₀, core := l₀, core_apply := hl₀
             expo_core := by rw [hcore, hexpo, hε]; simp
             crossing := cr, crossing_notMem := hcr }⟩
  · have hb' := isAnnularBand_comp_neg hb
    have h0 : (fun q : ℝ × ℝ => β (-q)) (0, 0) = β (0, 0) := by simp
    exact ⟨{ band := fun q => β (-q), isAnnularBand := hb', sign := ε, twist := f'
             twist_eq := fun z => (htw' z).trans
               (congrFun (Canon.Band.twist_comp_neg hb hb' _).symm z)
             markedAction_twist := hf'
             path := p₀.cast rfl h0
             core := l₀.symm.cast h0 h0
             core_apply := fun t => by
               show l₀ (unitInterval.symm t) = β (-((t : ℝ), (0 : ℝ)))
               rw [hl₀, unitInterval.coe_symm_eq, Prod.neg_mk, neg_zero,
                 show (1 : ℝ) - t = -(t : ℝ) + 1 by ring]
               exact hb.periodic _ _
             expo_core := by
               have h : (((p₀.cast rfl h0).trans (l₀.symm.cast h0 h0)).trans (p₀.cast rfl h0).symm :
                   Path _ _) = (p₀.trans l₀.symm).trans p₀.symm := by
                 refine Path.ext (funext fun t => ?_)
                 simp only [Path.trans_apply, Path.cast_coe, Path.symm_apply, comp_apply]
               have h' : fromPath (Path.Homotopic.Quotient.mk
                   ((p₀.trans l₀.symm).trans p₀.symm)) = (ι cp)⁻¹ := by
                 rw [← hcore, inv_def]
                 simp only [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm]
                 simp only [Path.Homotopic.Quotient.mk_trans,
                   Path.Homotopic.Quotient.trans_assoc]
               rw [h, h', map_inv, Surface.Johnson.expo_inv, hexpo, hε]
               simp
             crossing := cr.symm.cast (by simp) (by simp)
             crossing_notMem := fun t ht => by
               refine hcr (unitInterval.symm t) ?_
               obtain ⟨⟨u, s⟩, ⟨-, hs⟩, hus⟩ := ht
               exact ⟨(-u, -s), ⟨trivial, by constructor <;> linarith [hs.1, hs.2]⟩, hus⟩ }⟩

end StableMappingClass
