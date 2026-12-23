import Canon.Topology.FiberBundle.UniversalPrincipalBundle.Sanity
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# The printed universal bundles give the bundled ones

A numerable principal bundle with contractible total space is a universal principal bundle in
the bundled sense, and the printed cover form of numerability gives the partition-of-unity form.
-/

open Bundle MulOpposite
universe u

namespace UniversalPrincipalBundle

/-- A numerable principal `G`-bundle with contractible total space is, up to an equivariant
homeomorphism of total spaces, a universal principal bundle. -/
theorem exists_of_principalBundle_contractibleSpace {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {B : Type*} [TopologicalSpace B] (Q : PrincipalBundle.{u} G B)
    [ContractibleSpace Q.E] (hQ : Q.IsNumerable) :
    ∃ P : UniversalPrincipalBundle G, ∃ e : P.E ≃ₜ Q.E,
      ∀ (g : G) (x : P.E), e (g • x) = op g⁻¹ • e x := by
  let _ : MulAction G Q.E := MulAction.compHom Q.E (MulEquiv.inv' G).toMonoidHom
  have hsmul : ∀ (g : G) (x : Q.E), g • x = op g⁻¹ • x := fun _ _ ↦ rfl
  have hmk : ∀ p q : Q.E, Quotient.mk (MulAction.orbitRel G Q.E) p = Quotient.mk _ q ↔
      Q.proj p = Q.proj q := fun p q ↦ by
    rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact Q.proj_smul (op g⁻¹) q
    · intro h
      obtain ⟨g, hg⟩ := Q.exists_smul_eq h.symm
      exact ⟨g⁻¹, by rw [hsmul, inv_inv]; exact hg⟩
  let f : Quotient (MulAction.orbitRel G Q.E) → B :=
    Quotient.lift Q.proj fun p q h ↦ (hmk p q).1 (Quotient.sound h)
  have hf : Continuous f := continuous_quot_lift _ Q.continuous_proj
  have hfo : IsOpenMap f := fun V hV ↦ by
    have : f '' V = Q.proj '' (Quotient.mk _ ⁻¹' V) := by
      conv_lhs => rw [← Set.image_preimage_eq V Quotient.mk_surjective]
      rw [← Set.image_comp]
      rfl
    rw [this]
    exact Q.isOpenMap_proj _ (hV.preimage continuous_quotient_mk')
  let φ : Quotient (MulAction.orbitRel G Q.E) ≃ₜ B :=
    (Equiv.ofBijective f ⟨fun x y ↦ Quotient.inductionOn₂ x y fun p q h ↦ (hmk p q).2 h,
      fun b ↦ let ⟨p, hp⟩ := Q.surjective_proj b; ⟨Quotient.mk _ p, hp⟩⟩).toHomeomorphOfContinuousOpen
      hf hfo
  have hφ : ∀ p, φ (Quotient.mk _ p) = Q.proj p := fun _ ↦ rfl
  let S := {e : Trivialization G Q.proj // ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g}
  let S' := {e : Trivialization G (Quotient.mk (MulAction.orbitRel G Q.E)) //
    ∀ x ∈ e.source, ∀ g : G, (e (g⁻¹ • x)).2 = (e x).2 * g}
  let fwd : S → S' := fun t ↦
    ⟨{ toOpenPartialHomeomorph := t.1.toOpenPartialHomeomorph.transHomeomorph
         (φ.symm.prodCongr (Homeomorph.refl G))
       baseSet := φ ⁻¹' t.1.baseSet
       open_baseSet := t.1.open_baseSet.preimage φ.continuous
       source_eq := t.1.source_eq.trans rfl
       target_eq := by ext; simp [t.1.target_eq]
       proj_toFun := fun p hp ↦ (congrArg φ.symm (t.1.proj_toFun p hp)).trans
         (φ.symm_apply_eq.2 (hφ p).symm) },
     fun x hx g ↦ by
      show (t.1 (g⁻¹ • x)).2 = (t.1 x).2 * g
      rw [hsmul, inv_inv]
      exact t.2 x hx g⟩
  let back : S' → S := fun t ↦
    ⟨{ toOpenPartialHomeomorph := t.1.toOpenPartialHomeomorph.transHomeomorph
         (φ.prodCongr (Homeomorph.refl G))
       baseSet := φ.symm ⁻¹' t.1.baseSet
       open_baseSet := t.1.open_baseSet.preimage φ.symm.continuous
       source_eq := t.1.source_eq.trans (Set.ext fun p ↦ by
         simp [φ.symm_apply_eq.2 (hφ p).symm])
       target_eq := by ext; simp [t.1.target_eq]
       proj_toFun := fun p hp ↦ (congrArg φ (t.1.proj_toFun p hp)).trans (hφ p) },
     fun x hx g ↦ by
      show (t.1 (op g • x)).2 = (t.1 x).2 * g
      have h := t.2 x hx g
      rwa [hsmul, inv_inv] at h⟩
  let E : S ≃ S' :=
    { toFun := fwd
      invFun := back
      left_inv := fun t ↦ Subtype.ext (Trivialization.ext' _ _
        (OpenPartialHomeomorph.ext _ _ (fun p ↦ Prod.ext (φ.apply_symm_apply _) rfl)
          (fun q ↦ congrArg t.1.toOpenPartialHomeomorph.symm (Prod.ext (φ.apply_symm_apply _) rfl)) rfl)
        (Set.ext fun b ↦ by simp [fwd, back]))
      right_inv := fun t ↦ Subtype.ext (Trivialization.ext' _ _
        (OpenPartialHomeomorph.ext _ _ (fun p ↦ Prod.ext (φ.symm_apply_apply _) rfl)
          (fun q ↦ congrArg t.1.toOpenPartialHomeomorph.symm (Prod.ext (φ.symm_apply_apply _) rfl)) rfl)
        (Set.ext fun b ↦ by simp [fwd, back])) }
  obtain ⟨ρ, hρ⟩ := hQ
  have hnum : IsNumerable G Q.E := by
    refine ⟨⟨fun t ↦ (ρ (E.symm t)).comp ⟨φ, φ.continuous⟩, ?_, fun t x ↦ ρ.nonneg _ _,
      fun x _ ↦ ?_, fun x ↦ ?_⟩, fun t ↦ ?_⟩
    · exact (ρ.locallyFinite.preimage_continuous φ.continuous).comp_injective E.symm.injective
    · exact (finsum_comp_equiv E.symm).trans (ρ.sum_eq_one (Set.mem_univ (φ x)))
    · exact (finsum_comp_equiv E.symm).trans_le (ρ.sum_le_one (φ x))
    · refine (tsupport_comp_subset_preimage _ φ.continuous).trans fun x hx ↦ ?_
      have := hρ (E.symm t) hx
      simpa [E, back] using this
  exact ⟨{ E := Q.E
           mulAction := MulAction.compHom Q.E (MulEquiv.inv' G).toMonoidHom
           continuousSMul := ⟨(continuous_op.comp continuous_fst.inv).smul continuous_snd⟩
           free := fun g x h ↦ inv_eq_one.1 (Q.eq_one_of_smul_eq h)
           isNumerable := hnum },
    Homeomorph.refl _, fun _ _ ↦ rfl⟩

/-- The printed form of numerability: a locally finite cover by the sets where functions with
values in `[0, 1]` are positive, with an equivariant trivialisation over each, gives the partition
of unity of `IsNumerable`. -/
theorem isNumerable_of_exists_locallyFinite_cover {G : Type u} [Group G]
    [TopologicalSpace G] {E : Type u} [TopologicalSpace E] [MulAction G E] {ι : Type*}
    (U : ι → Set (Quotient (MulAction.orbitRel G E)))
    (lam : ι → C(Quotient (MulAction.orbitRel G E), ℝ))
    (e : ι → Trivialization G (Quotient.mk (MulAction.orbitRel G E)))
    (h01 : ∀ i b, lam i b ∈ Set.Icc (0 : ℝ) 1)
    (hU : ∀ i, lam i ⁻¹' Set.Ioc 0 1 = U i)
    (hfin : LocallyFinite U)
    (hcov : (⋃ i, U i) = Set.univ)
    (hbase : ∀ i, (e i).baseSet = U i)
    (hequiv : ∀ i, ∀ p ∈ (e i).source, ∀ g : G, (e i (g⁻¹ • p)).2 = (e i p).2 * g) :
    IsNumerable G E := by
  classical
  have hex : ∀ V : Set.range U, ∃ i, U i = V := fun V ↦ V.2
  choose idx hidx using hex
  let T := {e : Trivialization G (Quotient.mk (MulAction.orbitRel G E)) //
    ∀ p ∈ e.source, ∀ g : G, (e (g⁻¹ • p)).2 = (e p).2 * g}
  let ψ : Set.range U → T := fun V ↦ ⟨e (idx V), hequiv _⟩
  have hψ : Function.Injective ψ := fun V W h ↦ Subtype.ext <| by
    rw [← hidx V, ← hidx W, ← hbase, ← hbase]
    exact congrArg (fun e : T ↦ e.1.baseSet) h
  have hlam : ∀ V : Set.range U, {b | 0 < lam (idx V) b} = V := fun V ↦ by
    rw [← hidx V, ← hU]
    ext b
    exact ⟨fun h ↦ ⟨h, (h01 _ b).2⟩, fun h ↦ h.1⟩
  have hlf₀ : LocallyFinite fun V : Set.range U ↦ (V : Set (Quotient (MulAction.orbitRel G E))) := hfin.on_range
  have hcov' : ∀ b, ∃ V : Set.range U, b ∈ (V : Set (Quotient (MulAction.orbitRel G E))) := fun b ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ b : b ∈ ⋃ i, U i)
    exact ⟨⟨U i, i, rfl⟩, hi⟩
  let f : T → (Quotient (MulAction.orbitRel G E)) → ℝ := fun t ↦
    if h : ∃ V, ψ V = t then fun b ↦ lam (idx h.choose) b else 0
  have hfψ : ∀ V, f (ψ V) = fun b ↦ lam (idx V) b := fun V ↦ by
    have h : ∃ W, ψ W = ψ V := ⟨V, rfl⟩
    simp only [f, dif_pos h, hψ h.choose_spec]
  have hfc : ∀ t, Continuous (f t) := fun t ↦ by
    by_cases h : ∃ V, ψ V = t
    · obtain ⟨V, rfl⟩ := h
      rw [hfψ]; exact (lam (idx V)).continuous
    · simp only [f, dif_neg h]; exact continuous_const
  have hf0 : ∀ t b, 0 ≤ f t b := fun t b ↦ by
    by_cases h : ∃ V, ψ V = t
    · obtain ⟨V, rfl⟩ := h
      rw [hfψ]; exact (h01 _ b).1
    · simp only [f, dif_neg h, Pi.zero_apply, le_refl]
  have hfU : ∀ t b, 0 < f t b → b ∈ t.1.baseSet := fun t b hb ↦ by
    by_cases h : ∃ V, ψ V = t
    · obtain ⟨V, rfl⟩ := h
      rw [hfψ] at hb
      change b ∈ (e (idx V)).baseSet
      rw [hbase, hidx V, ← hlam V]
      exact hb
    · simp only [f, dif_neg h, Pi.zero_apply, lt_irrefl] at hb
  have hlf : LocallyFinite fun t ↦ Function.support (f t) := fun x ↦ by
    obtain ⟨s, hs, hfin'⟩ := hlf₀ x
    refine ⟨s, hs, (hfin'.image ψ).subset ?_⟩
    rintro t ⟨b, hb, hbs⟩
    by_cases h : ∃ V, ψ V = t
    · obtain ⟨V, rfl⟩ := h
      refine ⟨V, ⟨b, ?_, hbs⟩, rfl⟩
      show b ∈ (V : Set (Quotient (MulAction.orbitRel G E)))
      rw [← hlam V]
      have hb' : f (ψ V) b ≠ 0 := hb
      rw [hfψ] at hb'
      exact lt_of_le_of_ne (h01 _ b).1 (Ne.symm hb')
    · simp only [f, dif_neg h, Pi.zero_apply, Function.mem_support, ne_eq,
        not_true_eq_false] at hb
  have hpos : ∀ b, ∃ t, 0 < f t b := fun b ↦ by
    obtain ⟨V, hV⟩ := hcov' b
    refine ⟨ψ V, ?_⟩
    rw [hfψ]
    rw [← hlam V] at hV
    exact hV
  have hfin₁ : ∀ b, (Function.support fun t ↦ f t b).Finite := fun b ↦ hlf.point_finite b
  have hfin₂ : ∀ b, (Function.support fun t ↦ f t b ^ 2).Finite := fun b ↦
    (hfin₁ b).subset fun t ht ↦ by
      rw [Function.mem_support] at ht ⊢
      exact fun h ↦ ht (by rw [h, sq, zero_mul])
  let σ : (Quotient (MulAction.orbitRel G E)) → ℝ := fun b ↦ ∑ᶠ t, f t b
  let q : (Quotient (MulAction.orbitRel G E)) → ℝ := fun b ↦ ∑ᶠ t, f t b ^ 2
  have hσc : Continuous σ := continuous_finsum hfc hlf
  have hqc : Continuous q := continuous_finsum (fun t ↦ (hfc t).pow 2)
    (hlf.subset fun t b hb ↦ by
      rw [Function.mem_support] at hb ⊢
      exact fun h ↦ hb (by rw [h, sq, zero_mul]))
  have hσ : ∀ b, 0 < σ b := fun b ↦ by
    obtain ⟨t, ht⟩ := hpos b
    exact ht.trans_le (single_le_finsum t (hfin₁ b) fun t ↦ hf0 t b)
  have hq : ∀ b, 0 < q b := fun b ↦ by
    obtain ⟨t, ht⟩ := hpos b
    exact (pow_pos ht 2).trans_le (single_le_finsum t (hfin₂ b) fun t ↦ sq_nonneg _)
  let c : (Quotient (MulAction.orbitRel G E)) → ℝ := fun b ↦ q b / (2 * σ b)
  have hcc : Continuous c :=
    hqc.div (continuous_const.mul hσc) fun b ↦ (mul_pos two_pos (hσ b)).ne'
  have hc : ∀ b, 0 < c b := fun b ↦ div_pos (hq b) (mul_pos two_pos (hσ b))
  have hbig : ∀ b, ∃ t, c b < f t b := fun b ↦ by
    by_contra! H
    have h1 : q b ≤ ∑ᶠ t, f t b * c b :=
      finsum_le_finsum' (hfin₂ b) ((hfin₁ b).subset fun t ht ↦ by
        rw [Function.mem_support] at ht ⊢
        exact fun h ↦ ht (by rw [h, zero_mul])) fun t ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_left (H t) (hf0 t b)
    rw [← finsum_mul' _ _ (hfin₁ b)] at h1
    have h2 : σ b * c b = q b / 2 := by
      change σ b * (q b / (2 * σ b)) = q b / 2
      rw [mul_comm 2, ← div_div, mul_div_assoc', mul_div_cancel₀ _ (hσ b).ne']
    have h3 : q b ≤ q b / 2 := h1.trans h2.le
    linarith [hq b]
  let k : T → (Quotient (MulAction.orbitRel G E)) → ℝ := fun t b ↦ max (f t b - c b) 0
  have hkc : ∀ t, Continuous (k t) := fun t ↦ ((hfc t).sub hcc).max continuous_const
  have hk0 : ∀ t b, 0 ≤ k t b := fun t b ↦ le_max_right _ _
  have hks : ∀ t, Function.support (k t) ⊆ Function.support (f t) := fun t b hb ↦ by
    rw [Function.mem_support] at hb ⊢
    intro h
    apply hb
    change max (f t b - c b) 0 = 0
    rw [h, zero_sub, max_eq_right (neg_nonpos.2 (hc b).le)]
  have hkt : ∀ t, tsupport (k t) ⊆ t.1.baseSet := fun t ↦ by
    have hcl : IsClosed {b | c b ≤ f t b} := isClosed_le hcc (hfc t)
    refine (closure_minimal (fun b hb ↦ ?_) hcl).trans fun b hb ↦ hfU t b ((hc b).trans_le hb)
    by_contra h
    exact hb (max_eq_right (by linarith [not_le.1 (show ¬ c b ≤ f t b from h)]))
  have hklf : LocallyFinite fun t ↦ Function.support (k t) := hlf.subset hks
  have hkfin : ∀ b, (Function.support fun t ↦ k t b).Finite := fun b ↦ hklf.point_finite b
  let S : (Quotient (MulAction.orbitRel G E)) → ℝ := fun b ↦ ∑ᶠ t, k t b
  have hSc : Continuous S := continuous_finsum hkc hklf
  have hS : ∀ b, 0 < S b := fun b ↦ by
    obtain ⟨t, ht⟩ := hbig b
    exact (lt_max_of_lt_left (sub_pos.2 ht)).trans_le
      (single_le_finsum t (hkfin b) fun t ↦ hk0 t b)
  have hsum : ∀ b, ∑ᶠ t, k t b / S b = 1 := fun b ↦ by
    simp only [div_eq_mul_inv]
    rw [← finsum_mul' _ _ (hkfin b)]
    exact mul_inv_cancel₀ (hS b).ne'
  refine ⟨⟨fun t ↦ ⟨fun b ↦ k t b / S b, (hkc t).div hSc fun b ↦ (hS b).ne'⟩,
    hklf.subset fun t b hb ↦ ?_, fun t b ↦ div_nonneg (hk0 t b) (hS b).le,
    fun b _ ↦ hsum b, fun b ↦ (hsum b).le⟩, fun t ↦ ?_⟩
  · exact fun h ↦ hb (show k t b / S b = 0 by rw [h, zero_div])
  · refine (closure_mono fun b hb ↦ ?_).trans (hkt t)
    exact fun h ↦ hb (show k t b / S b = 0 by rw [h, zero_div])

end UniversalPrincipalBundle
