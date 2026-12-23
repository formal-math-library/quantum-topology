import Canon.Lemmas.Braid.GammaGroup.LowerCentral
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.GroupTheory.AutLowerCentralCommutator
import Canon.Lemmas.Surface.BoundaryShear
import Canon.Surface.JohnsonFiltration
import Canon.Surface.TorelliGroup.Sanity

/-!
# Tests for the Johnson filtration

The independence of the representative, the term of index `0`, the decrease in the index, the term
of index `1` of a connected surface as the Torelli group for both versions, the lower central
series of the Torelli group inside the filtration for both versions, and classes outside the
filtration: a shear that fixes the boundary, and the linear classes of the torus.
-/

noncomputable section

namespace Surface

open scoped Manifold ContDiff commutatorElement
open CategoryTheory AlgebraicTopology

open TorelliGroupSanity

universe u

/-- The terms of the lower central series correspond in the opposite group. -/
theorem mem_lowerCentralSeries_op {G : Type*} [Group G] (k : ℕ) (y : Gᵐᵒᵖ) :
    y ∈ (⊤ : Subgroup Gᵐᵒᵖ).lowerCentralSeries k ↔
      y.unop ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
  have h : ((⊤ : Subgroup G).lowerCentralSeries k).map (MulEquiv.inv' G).toMonoidHom =
      (⊤ : Subgroup Gᵐᵒᵖ).lowerCentralSeries k := by
    rw [Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (MulEquiv.inv' G).surjective]
  rw [← h, Subgroup.mem_map_equiv]
  exact inv_mem_iff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- Acting as the identity of the nilpotent quotient, element by element. -/
theorem map_lowerCentralQuotient_eq_id_iff {G : Type*} [Group G] (θ : G →* G) (k : ℕ) :
    (QuotientGroup.map _ _ θ (Group.lowerCentralSeries_le_comap _ k)) = MonoidHom.id _ ↔
      ∀ y, (θ y)⁻¹ * y ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
  refine ⟨fun h y => QuotientGroup.eq.1 (DFunLike.congr_fun h (QuotientGroup.mk y)),
    fun h => QuotientGroup.monoidHom_ext _ ?_⟩
  ext y
  exact QuotientGroup.eq.2 (h y)

/-- Every representative of a class in the `k`-th term acts trivially modulo `Γ_{k+1}`. -/
theorem mk_mem_johnsonFiltration_iff {x₀ : S} (hx₀ : x₀ ∈ I.boundary S) (k : ℕ)
    (f : diffeoGroup o (∅ : Set S)) :
    (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ johnsonFiltration o x₀ hx₀ k ↔
      ∀ y, (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) y)⁻¹ * y ∈
        (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries k := by
  rw [← map_lowerCentralQuotient_eq_id_iff]
  refine ⟨?_, fun h => ⟨f, rfl, h⟩⟩
  rintro ⟨f', he, h⟩
  obtain ⟨F, hF, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 he
  have hc : Continuous (fun p : ℝ × S => F p.1 p.2) := hs.continuous
  have e : FundamentalGroup.mapOfEq ((f' : S ≃ₜ S) : C(S, S)) (f'.2.1.2 x₀ hx₀) =
      FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) := by
    refine FundamentalGroup.mapOfEq_eq_of_homotopicRel ⟨{
      toFun := fun p => F (p.1 : ℝ) p.2
      continuous_toFun :=
        hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => by simp [h0]
      map_one_left := fun x => by simp [h1]
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff.1 hx]
        exact ((hF _).1.2 x₀ hx₀).trans (f'.2.1.2 x₀ hx₀).symm }⟩ _ _
  rwa [← e]

/-- The term of index `0` is everything. -/
theorem johnsonFiltration_zero {x₀ : S} (hx₀ : x₀ ∈ I.boundary S) :
    johnsonFiltration o x₀ hx₀ 0 = ⊤ := by
  refine eq_top_iff.2 fun φ _ => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact (mk_mem_johnsonFiltration_iff o hx₀ 0 f).2 fun _ => Subgroup.mem_top _

/-- The filtration decreases. -/
theorem johnsonFiltration_antitone {x₀ : S} (hx₀ : x₀ ∈ I.boundary S) :
    Antitone (johnsonFiltration o x₀ hx₀) := by
  intro k l hkl φ hφ
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [mk_mem_johnsonFiltration_iff] at hφ ⊢
  exact fun y => Subgroup.lowerCentralSeries_antitone _ hkl (hφ y)

/-- The version in outer automorphisms decreases. -/
theorem outerJohnsonFiltration_antitone (x₀ : S) :
    Antitone (outerJohnsonFiltration o x₀) := by
  rintro k l hkl _ ⟨f, γ, rfl, h⟩
  rw [map_lowerCentralQuotient_eq_id_iff] at h
  exact ⟨f, γ, rfl, (map_lowerCentralQuotient_eq_id_iff _ _).2 fun y =>
    Subgroup.lowerCentralSeries_antitone _ hkl (h y)⟩

/-- The version in outer automorphisms has everything in index `0`, the space being path
connected. -/
theorem outerJohnsonFiltration_zero [PathConnectedSpace S] (x₀ : S) :
    outerJohnsonFiltration o x₀ 0 = ⊤ := by
  refine eq_top_iff.2 fun φ _ => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact ⟨f, PathConnectedSpace.somePath _ _, rfl,
    (map_lowerCentralQuotient_eq_id_iff _ _).2 fun _ => Subgroup.mem_top _⟩

/-- At a base point on the boundary, acting by automorphisms implies acting by outer ones. -/
theorem johnsonFiltration_le_outerJohnsonFiltration {x₀ : S} (hx₀ : x₀ ∈ I.boundary S) (k : ℕ) :
    johnsonFiltration o x₀ hx₀ k ≤ outerJohnsonFiltration o x₀ k := by
  rintro _ ⟨f, rfl, h⟩
  refine ⟨f, (Path.refl x₀).cast (f.2.1.2 x₀ hx₀) rfl, rfl,
    (map_lowerCentralQuotient_eq_id_iff _ _).2 fun y => ?_⟩
  rw [map_lowerCentralQuotient_eq_id_iff] at h
  have hy : ((f : S ≃ₜ S).mulAutFundamentalGroup
      ((Path.refl x₀).cast (f.2.1.2 x₀ hx₀) rfl) y).unop =
      FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) y.unop := by
    change FundamentalGroup.fundamentalGroupMulEquivOfPath _
      (FundamentalGroup.map ((f : S ≃ₜ S) : C(S, S)) x₀ y.unop) = _
    have hg : ∀ (z : S) (e : ((f : S ≃ₜ S) : C(S, S)) x₀ = z) (p : FundamentalGroup S x₀),
        FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl z).cast e rfl)
          (FundamentalGroup.map ((f : S ≃ₜ S) : C(S, S)) x₀ p) =
        FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) e p := by
      rintro z rfl p
      exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).trans
        (FundamentalGroup.mapOfEq_rfl_apply _ p).symm
    exact hg x₀ (f.2.1.2 x₀ hx₀) y.unop
  rw [mem_lowerCentralSeries_op, MulOpposite.unop_mul, MulOpposite.unop_inv]
  exact (Subgroup.Normal.mem_comm_iff inferInstance).1 (hy ▸ h y.unop)

variable [PathConnectedSpace S]

/-- For a connected surface the term of index `1` is the Torelli group. -/
theorem johnsonFiltration_one {x₀ : S} (hx₀ : x₀ ∈ I.boundary S) :
    johnsonFiltration o x₀ hx₀ 1 = torelliGroup o := by
  ext φ
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [mk_mem_johnsonFiltration_iff]
  let ψ : ModuleCat.of ℤ (ULift.{u} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  have hc : ∀ (z : S) (e : ((f : S ≃ₜ S) : C(S, S)) x₀ = z) (y : FundamentalGroup S x₀),
      Hurewicz.loopClass ψ z
          (Additive.ofMul (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) e y)) =
        (torelliGroup.action o (QuotientGroup.mk f)).hom.hom
          (Hurewicz.loopClass ψ x₀ (Additive.ofMul y)) := by
    rintro z rfl y
    rw [action_mk_hom, FundamentalGroup.mapOfEq_rfl_apply]
    exact (Hurewicz.loopClass_map ψ _ x₀ (Additive.ofMul y)).symm
  have hiff : ∀ y : FundamentalGroup S x₀,
      (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) y)⁻¹ * y ∈
          (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 1 ↔
        (torelliGroup.action o (QuotientGroup.mk f)).hom.hom
          (Hurewicz.loopClass ψ x₀ (Additive.ofMul y)) =
            Hurewicz.loopClass ψ x₀ (Additive.ofMul y) := by
    intro y
    rw [← hc x₀ (f.2.1.2 x₀ hx₀) y,
      show (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 1 = commutator _ from rfl, ← Hurewicz.loopClass_eq_zero_iff ψ, ofMul_mul, ofMul_inv, map_add,
      map_neg, neg_add_eq_zero]
    exact Iff.rfl
  simp only [hiff]
  refine ⟨fun h => MonoidHom.mem_ker.2 (Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))),
    fun h y => ?_⟩
  · obtain ⟨y, rfl⟩ := Hurewicz.loopClass_surjective ψ x₀ x
    exact h y.toMul
  · rw [MonoidHom.mem_ker.1 h]
    rfl

/-- For a connected surface the outer term of index `1` is the Torelli group. -/
theorem outerJohnsonFiltration_one (x₀ : S) :
    outerJohnsonFiltration o x₀ 1 = torelliGroup o := by
  let ψ : ModuleCat.of ℤ (ULift.{u} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  have hiff : ∀ (f : diffeoGroup o (∅ : Set S)) (γ : Path ((f : S ≃ₜ S) x₀) x₀)
      (y : FundamentalGroup.Concat S x₀),
      ((f : S ≃ₜ S).mulAutFundamentalGroup γ y)⁻¹ * y ∈
          (⊤ : Subgroup (FundamentalGroup.Concat S x₀)).lowerCentralSeries 1 ↔
        (torelliGroup.action o (QuotientGroup.mk f)).hom.hom
          (Hurewicz.loopClass ψ x₀ (Additive.ofMul y.unop)) =
            Hurewicz.loopClass ψ x₀ (Additive.ofMul y.unop) := by
    intro f γ y
    have e : Hurewicz.loopClass ψ x₀
        (Additive.ofMul ((f : S ≃ₜ S).mulAutFundamentalGroup γ y).unop) =
        (torelliGroup.action o (QuotientGroup.mk f)).hom.hom
          (Hurewicz.loopClass ψ x₀ (Additive.ofMul y.unop)) := by
      have hy : ((f : S ≃ₜ S).mulAutFundamentalGroup γ y).unop =
          FundamentalGroup.fundamentalGroupMulEquivOfPath
            (γ : Path (((f : S ≃ₜ S) : C(S, S)) x₀) x₀)
            (FundamentalGroup.map ((f : S ≃ₜ S) : C(S, S)) x₀ y.unop) := rfl
      have hp : ∀ {z : S} (p : FundamentalGroup S z) (q : Path z x₀),
          Hurewicz.loopClass ψ x₀
              (Additive.ofMul (FundamentalGroup.fundamentalGroupMulEquivOfPath q p)) =
            Hurewicz.loopClass ψ z (Additive.ofMul p) := fun p q =>
        Hurewicz.loopClass_fundamentalGroupMulEquivOfPath ψ q (Additive.ofMul p)
      have hm := Hurewicz.loopClass_map ψ ((f : S ≃ₜ S) : C(S, S)) x₀ (Additive.ofMul y.unop)
      rw [hy, hp, action_mk_hom]
      exact hm.symm
    rw [← e, mem_lowerCentralSeries_op, MulOpposite.unop_mul, MulOpposite.unop_inv,
      show (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 1 = commutator _ from rfl,
      ← Hurewicz.loopClass_eq_zero_iff ψ, ofMul_mul, ofMul_inv, map_add, map_neg,
      add_neg_eq_zero, eq_comm]
    exact Iff.rfl
  ext φ
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨f, γ, rfl, h⟩
    rw [map_lowerCentralQuotient_eq_id_iff] at h
    refine MonoidHom.mem_ker.2 (Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
    obtain ⟨y, rfl⟩ := Hurewicz.loopClass_surjective ψ x₀ x
    exact (hiff f γ (MulOpposite.op y.toMul)).1 (h _)
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    refine ⟨f, PathConnectedSpace.somePath _ _, rfl,
      (map_lowerCentralQuotient_eq_id_iff _ _).2 fun y => (hiff f _ y).2 ?_⟩
    rw [MonoidHom.mem_ker.1 h]
    rfl

/-- Property: `I(k) ⊆ M(k)`, the lower central series of the Torelli group lies in the filtration,
as the commutator of a class of index `1` and one of index `k` has index `k + 1`. -/
theorem lowerCentralSeries_torelliGroup_le {x₀ : S} (hx₀ : x₀ ∈ I.boundary S) (k : ℕ) :
    (torelliGroup o).lowerCentralSeries k ≤ johnsonFiltration o x₀ hx₀ (k + 1) := by
  induction k with
  | zero => simp [johnsonFiltration_one]
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono ih (johnsonFiltration_one o hx₀).ge).trans ?_
    rw [Subgroup.commutator_le]
    intro φ hφ ψ hψ
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ψ
    rw [mk_mem_johnsonFiltration_iff] at hφ hψ
    let Φ : diffeoGroup o (∅ : Set S) → (FundamentalGroup S x₀ →* FundamentalGroup S x₀) :=
      fun a => FundamentalGroup.mapOfEq ((a : S ≃ₜ S) : C(S, S)) (a.2.1.2 x₀ hx₀)
    have hΦ : ∀ a b y, Φ (a * b) y = Φ a (Φ b y) := fun a b y =>
      (DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp ((b : S ≃ₜ S) : C(S, S))
        ((a : S ≃ₜ S) : C(S, S)) (b.2.1.2 x₀ hx₀) (a.2.1.2 x₀ hx₀) ((a * b).2.1.2 x₀ hx₀)) y).symm
    have hone : ∀ y, Φ 1 y = y := fun y =>
      (FundamentalGroup.mapOfEq_rfl_apply _ y).trans (FundamentalGroup.map_id_apply x₀ y)
    set N := (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries (k + 2)
    have right : ∀ (a : diffeoGroup o (∅ : Set S)) (j : ℕ),
        (∀ y, (Φ a y)⁻¹ * y ∈ (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries j) →
        ∀ y, Φ a y * y⁻¹ ∈ (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries j :=
      fun a j h y => by simpa [map_inv] using h y⁻¹
    have hf := right f _ hφ
    have hg := right g _ hψ
    have hcomm : ∀ y, (QuotientGroup.mk (Φ f (Φ g y)) : _ ⧸ N) = QuotientGroup.mk (Φ g (Φ f y)) := by
      intro y
      have h₁ := Subgroup.map_mul_inv_mem_lowerCentralSeries_add (Φ f) hf 1 _ (hg y)
      have h₂ := Subgroup.map_mul_inv_mem_lowerCentralSeries_add (Φ g) hg (k + 1) _ (hf y)
      rw [show 1 + (k + 1) = k + 2 by omega] at h₁
      have hc := Subgroup.commutator_lowerCentralSeries_le ⊤ 1 (k + 1)
        (Subgroup.commutator_mem_commutator (hg y) (hf y))
      rw [map_mul, map_inv] at h₁ h₂
      let π : FundamentalGroup S x₀ →* FundamentalGroup S x₀ ⧸ N := QuotientGroup.mk' N
      have hπ : ∀ z ∈ N, π z = 1 := fun z => (QuotientGroup.eq_one_iff z).2
      show π (Φ f (Φ g y)) = π (Φ g (Φ f y))
      have e₁ := hπ _ h₁
      have e₂ := hπ _ h₂
      have e₃ := hπ _ (Subgroup.lowerCentralSeries_antitone _ (by omega) hc)
      simp only [map_mul, map_inv, mul_inv_rev, inv_inv, commutatorElement_def] at e₁ e₂ e₃
      generalize π (Φ f (Φ g y)) = P at *
      generalize π (Φ g (Φ f y)) = Q at *
      generalize π (Φ f y) = F at *
      generalize π (Φ g y) = G at *
      generalize π y = Y at *
      have hP : P = G * Y⁻¹ * F := by
        rw [← inv_inv (G * Y⁻¹ * F), eq_inv_iff_mul_eq_one, ← e₁]; group
      have hQ : Q = F * Y⁻¹ * G := by
        rw [← inv_inv (F * Y⁻¹ * G), eq_inv_iff_mul_eq_one, ← e₂]; group
      rw [hP, hQ, ← mul_inv_eq_one, ← e₃]
      group
    refine (mk_mem_johnsonFiltration_iff o hx₀ _ (f * g * f⁻¹ * g⁻¹)).2 fun y => ?_
    refine QuotientGroup.eq.1 ?_
    obtain ⟨z, rfl⟩ : ∃ z, Φ (g * f) z = y :=
      ⟨Φ (g * f)⁻¹ y, by rw [← hΦ, mul_inv_cancel]; exact hone y⟩
    show (QuotientGroup.mk (Φ (f * g * f⁻¹ * g⁻¹) (Φ (g * f) z)) : _ ⧸ N) = _
    rw [← hΦ, show f * g * f⁻¹ * g⁻¹ * (g * f) = f * g by group, hΦ, hΦ]
    exact hcomm z

omit [PathConnectedSpace S] in
/-- A member of the outer filtration has, along some path, an automorphism that is trivial modulo
the term `k`. -/
theorem mem_outerJohnsonFiltration_iff (x₀ : S) (k : ℕ) (φ : Mod o (∅ : Set S)) :
    φ ∈ outerJohnsonFiltration o x₀ k ↔
      ∃ (f : diffeoGroup o (∅ : Set S)) (γ : Path ((f : S ≃ₜ S) x₀) x₀),
        QuotientGroup.mk f = φ ∧ ∀ y, (f : S ≃ₜ S).mulAutFundamentalGroup γ y * y⁻¹ ∈
          (⊤ : Subgroup (FundamentalGroup.Concat S x₀)).lowerCentralSeries k := by
  refine exists_congr fun f => exists_congr fun γ => and_congr_right fun _ => ?_
  rw [map_lowerCentralQuotient_eq_id_iff]
  refine forall_congr' fun y => ?_
  rw [← inv_mem_iff (x := _ * y⁻¹), mul_inv_rev, inv_inv]
  exact Subgroup.Normal.mem_comm_iff inferInstance

omit [PathConnectedSpace S] in
/-- The identity acts along any path by a conjugation. -/
theorem exists_mulAutFundamentalGroup_eq_conj {x₀ : S} {h : S ≃ₜ S} (hh : h = 1)
    (p : Path (h x₀) x₀) :
    ∃ c, h.mulAutFundamentalGroup p = MulAut.conj c := by
  subst hh
  refine ⟨FundamentalGroup.Concat.mk (p.symm.trans (Path.refl x₀)), ?_⟩
  rw [Homeomorph.mulAutFundamentalGroup_change_path (1 : S ≃ₜ S) p (Path.refl x₀)]
  refine (mul_eq_left).2 (MulEquiv.ext fun y => ?_)
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
  obtain rfl : FundamentalGroup.Concat.mk a = y := by rw [FundamentalGroup.Concat.mk, ha]; rfl
  refine (Homeomorph.mulAutFundamentalGroup_concatMk _ _ a).trans
    (Homeomorph.concatMk_eq_concatMk ?_)
  have ha' : a.map (1 : S ≃ₜ S).continuous = a := Path.ext rfl
  change Path.Homotopic.Quotient.mk ((Path.refl x₀).symm.trans
    ((a.map (1 : S ≃ₜ S).continuous).trans (Path.refl x₀))) = _
  rw [ha']
  simp

/-- The lower central series of the Torelli group lies in the filtration read in outer
automorphisms: in the source's numbering, `I(k) ⊆ M(k)`. -/
theorem torelliGroup_lowerCentralSeries_le_outerJohnsonFiltration (x₀ : S) (j : ℕ) :
    (torelliGroup o).lowerCentralSeries j ≤ outerJohnsonFiltration o x₀ (j + 1) := by
  induction j with
  | zero =>
    rw [outerJohnsonFiltration_one]
    exact le_rfl
  | succ j ih =>
    refine Subgroup.commutator_le.2 fun φ hφ ψ hψ => ?_
    rw [← outerJohnsonFiltration_one o x₀] at hψ
    obtain ⟨g, δ, rfl, hb⟩ := (mem_outerJohnsonFiltration_iff o x₀ _ φ).1 (ih hφ)
    obtain ⟨f, γ, rfl, ha⟩ := (mem_outerJohnsonFiltration_iff o x₀ _ ψ).1 hψ
    rw [← commutatorElement_inv]
    refine inv_mem ((mem_outerJohnsonFiltration_iff o x₀ _ _).2 ?_)
    let η := PathConnectedSpace.somePath (((f⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) x₀) x₀
    let ζ := PathConnectedSpace.somePath (((g⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) x₀) x₀
    set a := (f : S ≃ₜ S).mulAutFundamentalGroup γ with hda
    set b := (g : S ≃ₜ S).mulAutFundamentalGroup δ with hdb
    obtain ⟨c, hc⟩ := exists_mulAutFundamentalGroup_eq_conj
      (show (f : S ≃ₜ S) * ((f⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) = 1 by simp)
      ((η.map (f : S ≃ₜ S).continuous).trans γ)
    obtain ⟨d, hd⟩ := exists_mulAutFundamentalGroup_eq_conj
      (show (g : S ≃ₜ S) * ((g⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) = 1 by simp)
      ((ζ.map (g : S ≃ₜ S).continuous).trans δ)
    rw [Homeomorph.mulAutFundamentalGroup_comp, ← hda, ← eq_inv_mul_iff_mul_eq] at hc
    rw [Homeomorph.mulAutFundamentalGroup_comp, ← hdb, ← eq_inv_mul_iff_mul_eq] at hd
    let Acts : (S ≃ₜ S) → MulAut (FundamentalGroup.Concat S x₀) → Prop := fun h θ =>
      ∃ p : Path (h x₀) x₀, h.mulAutFundamentalGroup p = θ
    have hmul : ∀ (h h' : S ≃ₜ S) θ θ', Acts h θ → Acts h' θ' → Acts (h * h') (θ * θ') := by
      rintro h h' θ θ' ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨_, Homeomorph.mulAutFundamentalGroup_comp h h' p q⟩
    obtain ⟨P, hP⟩ : Acts ((⁅f, g⁆ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S)
        (a * b * (a⁻¹ * MulAut.conj c) * (b⁻¹ * MulAut.conj d)) := by
      rw [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul]
      exact hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ ⟨γ, hda.symm⟩ ⟨δ, hdb.symm⟩) ⟨η, hc⟩) ⟨ζ, hd⟩
    have hconj : ∀ (θ : MulAut (FundamentalGroup.Concat S x₀)) (z),
        θ * MulAut.conj z = MulAut.conj (θ z) * θ := fun θ z => MulEquiv.ext fun y => by
      simp [map_mul, map_inv]
    obtain ⟨e, he⟩ : ∃ e, a * b * (a⁻¹ * MulAut.conj c) * (b⁻¹ * MulAut.conj d) =
        MulAut.conj e * ⁅a, b⁆ :=
      ⟨(a * b * a⁻¹) c * ⁅a, b⁆ d, by
        rw [map_mul, mul_assoc (MulAut.conj _), ← hconj ⁅a, b⁆ d, commutatorElement_def,
          ← mul_assoc (a * b) a⁻¹, hconj (a * b * a⁻¹) c]
        simp only [mul_assoc]⟩
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath e.unop)
    obtain rfl : FundamentalGroup.Concat.mk l = e := by rw [FundamentalGroup.Concat.mk, hl]; rfl
    refine ⟨⁅f, g⁆, P.trans l, map_commutatorElement (QuotientGroup.mk' _) f g, fun y => ?_⟩
    have hfix : ((⁅f, g⁆ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S).mulAutFundamentalGroup
        (P.trans l) = ⁅a, b⁆ := by
      have h := Homeomorph.mulAutFundamentalGroup_change_path
        ((⁅f, g⁆ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) P (P.trans l)
      rw [hP, he, show FundamentalGroup.Concat.mk (P.symm.trans (P.trans l)) =
        FundamentalGroup.Concat.mk l from Homeomorph.concatMk_eq_concatMk (by
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
            ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans])] at h
      exact (mul_left_cancel h).symm
    rw [hfix]
    exact MulAut.commutatorElement_mul_inv_mem ha hb y

/-- On the torus a linear class other than the identity is in no term of positive index. -/
theorem modHom_notMem_outerJohnsonFiltration
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hA : A ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    (x₀ : Circle × Circle) : Torus.modHom o A ∉ outerJohnsonFiltration o x₀ k := by
  intro h
  have h1 := outerJohnsonFiltration_antitone o x₀ hk h
  rw [outerJohnsonFiltration_one] at h1
  exact hA ((modHom_mem_torelliGroup_iff o A).1 h1)

/-- At a base point on the boundary, the shear of the torus times a half line is in no term of
positive index. -/
theorem boundaryShear_notMem_johnsonFiltration {k : ℕ} (hk : 1 ≤ k) :
    (QuotientGroup.mk (BoundaryShear.member BoundaryShear.orientation) :
        Mod BoundaryShear.orientation (∅ : Set BoundaryShear.space)) ∉
      johnsonFiltration BoundaryShear.orientation BoundaryShear.basePoint
        BoundaryShear.basePoint_mem k := fun h => by
  obtain ⟨y, hy⟩ := BoundaryShear.exists_mapOfEq_inv_mul_notMem
    ((BoundaryShear.member BoundaryShear.orientation).2.1.2 _ BoundaryShear.basePoint_mem)
  have h1 := (mk_mem_johnsonFiltration_iff BoundaryShear.orientation BoundaryShear.basePoint_mem 1
    (BoundaryShear.member BoundaryShear.orientation)).1
    (johnsonFiltration_antitone BoundaryShear.orientation BoundaryShear.basePoint_mem hk h) y
  exact hy h1

end Surface

end
