import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTower
import Canon.RepresentationTheory.GeometricLanglands.DrinfeldCompactification.Sanity
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon AlgebraicGeometry.Drinfeld
  DrinfeldCompactificationSanity TensorProduct

namespace QTowerSanity

/-- The zero form `κ = 0 : Λ^i E → N`. -/
def zeroKappa {Y : Scheme.{u}} (E N : Y.Modules) (i : ℕ) : E.AlternatingHom N i where
  app _ := 0
  naturality _ _ := by simp only [homOfLE_leOfHom, AlternatingMap.zero_apply, map_zero]

/-- The zero forms satisfy the Plücker relations. -/
theorem isPlucker_zero {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {N : ℕ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (k : ℕ) :
    AlternatingMap.IsPlucker (R := R) (E := E) (N := N) k (fun _ _ _ ↦ 0) := by
  intro a b hb hba ha m hm hm0 v w
  simp only [AlternatingMap.zero_apply, tmul_zero, dite_eq_ite, ite_self, Finset.sum_const_zero]

variable {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S)

/-- Over a nonempty `T` with `X_T = ∅`, `Bun'_n(T)` is empty: `κ_1` must be nonzero on a fibre.
Catalogue: rt-def-drinfeld-compactification-moduli-rank-n-bundles. -/
theorem bunPrime_isEmpty [Nonempty T.left] [IsEmpty (family p T)]
    (ω : X.CharacterLineBundles ℤ) (n : ℕ) : IsEmpty (BunPrime p T ω n) :=
  ⟨fun q ↦ by
    obtain ⟨y, -⟩ := q.nonzero 1 one_pos le_rfl (Classical.arbitrary T.left)
    exact isEmptyElim y⟩

/-- The fibre of `π : Bun'_n → Bun_n` over `E`: a map `κ_1^* : E → Ω^{-(n-1)}` nonzero on every
fibre (`κ_1 : Ω^{n-1} → M`), with the rank-one Plücker relation `κ v ⊗ κ w = κ w ⊗ κ v`, lifts
`E` to a point of `Bun'_n`.
Catalogue: rt-def-drinfeld-compactification-moduli-rank-n-bundles. -/
theorem bunPrime_proj_fibre (ω : X.CharacterLineBundles ℤ) (n : ℕ) (q₀ : InterpolatingQ p T ω n 0)
    (κ : q₀.dual.AlternatingHom (family.const p T (ω.line (-((n - 1 : ℕ) : ℤ)))) 1)
    (hκ : κ.IsFibrewiseNonzero (pullback.snd p T.hom))
    (hsymm : ∀ V : (family p T).Opens, IsAffineOpen V → ∀ v w : Fin 1 → Γ(q₀.dual, V),
      κ.app V v ⊗ₜ[Γ(family p T, V)] κ.app V w = κ.app V w ⊗ₜ κ.app V v) :
    ∃ q : BunPrime p T ω n, BunPrime.proj.obj q = q₀ := by
  have hd : pluckerDegree n 1 = n - 1 := by
    simp only [pluckerDegree, Finset.range_one, Finset.sum_singleton, tsub_zero]
  revert κ
  rw [← hd]
  intro κ hκ hsymm
  obtain ⟨E, hE, κ0, nz0, pl0⟩ := q₀
  refine ⟨⟨E, hE, fun
      | 1, _, _ => κ
      | 0, h, _ => absurd h (lt_irrefl 0)
      | _ + 2, _, h => absurd h (by omega), fun
      | 1, _, _ => hκ
      | 0, h, _ => absurd h (lt_irrefl 0)
      | _ + 2, _, h => absurd h (by omega), fun V hV ↦ ?_⟩, ?_⟩
  · intro a b hb hba ha m hm hm0 v w
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    obtain rfl : m = 1 := by omega
    have hs : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by
      simpa only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.card_singleton] using
        Finset.powersetCard_self (Finset.univ : Finset (Fin 1))
    rw [hs, Finset.sum_singleton, dif_pos (Finset.card_fin 1)]
    simp only [comp_fin_one, extend_fin_one]
    exact hsymm V hV v w
  · show PluckerData.mk _ _ _ _ _ = _
    congr 1
    funext i hi hk
    exact absurd hk (by omega)

/-- Over `X_T = ∅`, `Q_{1,ex}(T)` has the point `(E, κ_1 = 0)`: `κ_1` may vanish.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
theorem pluckerDataEx_one_nonempty [IsEmpty (family p T)] (L : ℕ → (family p T).Modules)
    (n : ℕ) : Nonempty (PluckerDataEx p T L n 1) :=
  ⟨{ dual := L 0
     dual_rank := fun y ↦ isEmptyElim y
     kappa := fun i _ _ ↦ zeroKappa _ _ i
     nonzero := fun i hi hk ↦ absurd hk (by omega)
     plucker := fun _ _ ↦ isPlucker_zero 1 }⟩

/-- Over a nonempty `T` with `X_T = ∅`, `Q_{2,ex}(T)` is empty: only `κ_2` may vanish.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
theorem pluckerDataEx_two_isEmpty [Nonempty T.left] [IsEmpty (family p T)]
    (L : ℕ → (family p T).Modules) (n : ℕ) : IsEmpty (PluckerDataEx p T L n 2) :=
  ⟨fun q ↦ by
    obtain ⟨y, -⟩ := q.nonzero 1 one_pos one_lt_two (Classical.arbitrary T.left)
    exact isEmptyElim y⟩

/-- `Q_k ⊂ Q_{k,ex}` is a full subgroupoid: isomorphisms in `Q_{k,ex}` respect every `κ_i`.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
theorem toEx_full (L : ℕ → (family p T).Modules) (n k : ℕ) :
    (PluckerData.toEx (p := p) (T := T) (L := L) (n := n) (k := k)).Full :=
  ⟨fun {_ _} f ↦ ⟨PluckerData.Hom.mk (PluckerDataEx.Hom.iso f)
    fun i hi hk ↦ PluckerDataEx.Hom.comm f i hi hk, rfl⟩⟩

variable {p T} {ω : X.CharacterLineBundles ℤ} {n k : ℕ} {d : Fin k → ℕ}

/-- At a point of `^dQ_k`, `κ_{j+1}^*` vanishes along `D_{j+1}`: its values lie in `I_D · Ω^{-⋯}`.
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
theorem pluckerStratum_kappa_mem (x : PluckerStratum p T ω n d) (j : Fin k)
    (V : (family p T).affineOpens) (v : Fin (j + 1) → Γ(x.dual, V)) :
    (x.kappa (j + 1) (Nat.succ_pos j) j.isLt).app V v ∈
      (x.divisor j).ideal V • (⊤ : Submodule Γ(family p T, V) _) := by
  rw [← x.cutOut j V]
  exact Submodule.subset_span ⟨v, rfl⟩

/-- At a point of `^dQ_k`, `κ_{j+1}^*` vanishes nowhere else: its values generate `I_D · Ω^{-⋯}`.
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
theorem pluckerStratum_ideal_le (x : PluckerStratum p T ω n d) (j : Fin k)
    (V : (family p T).affineOpens) :
    (x.divisor j).ideal V • (⊤ : Submodule Γ(family p T, V) _) ≤
      Submodule.span Γ(family p T, V)
        (Set.range ((x.kappa (j + 1) (Nat.succ_pos j) j.isLt).app V)) :=
  (x.cutOut j V).ge

/-- Every ring of sections of an empty scheme is zero. -/
theorem subsingleton_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y] (W : Y.Opens) :
    Subsingleton Γ(Y, W) := by
  have hW : W = ⊥ := TopologicalSpace.Opens.ext (Set.eq_empty_of_isEmpty _)
  subst hW
  let t := (Y.sheaf.isTerminalOfEmpty).from (CommRingCat.of PUnit)
  refine ⟨fun a b ↦ ?_⟩
  have h : (1 : Γ(Y, ⊥)) = 0 :=
    (map_one t.hom).symm.trans ((congrArg t.hom (Subsingleton.elim 1 0)).trans (map_zero t.hom))
  rw [← one_mul a, ← one_mul b, h, zero_mul, zero_mul]

/-- `O^0 = 0`. -/
theorem isZero_free_zero {Y : Scheme.{u}} :
    IsZero (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 0))) :=
  (IsZero.iff_id_eq_zero _).2 (Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _) _ _
    fun ⟨j⟩ ↦ j.elim0)

variable (p T) in
/-- The empty divisor (ideal `⊤`) has degree `0`: `⊤ ∈ X^(0)(T)`.
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
theorem top_mem_effectiveDivisors_zero : ⊤ ∈ effectiveDivisors p T 0 := by
  refine ⟨inferInstance, fun y ↦
    ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩, ⟨IsZero.iso ?_ isZero_free_zero⟩⟩⟩
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext x
  exact (subsingleton_of_isEmpty (Y := (⊤ : (family p T).IdealSheafData).subscheme) _).elim _ _

/-- Over `𝔸¹_ℚ`, the divisors `D_i` of a point of `^dQ_k` are determined by its point of `Q_k`
(so `^dQ_k → Q_k` is the inclusion of a full subgroupoid).
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
theorem pluckerStratum_divisor_unique {n k : ℕ} {d : Fin k → ℕ}
    (x y : PluckerStratum a1Proj T0 omegaA1 n d) (h : x.toPluckerData = y.toPluckerData) :
    x.divisor = y.divisor := by
  revert h
  obtain ⟨q, Dx, -, hx⟩ := x
  obtain ⟨q', Dy, -, hy⟩ := y
  rintro (rfl : q = q')
  funext j
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  let U : (family a1Proj T0).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have e : Γ(family a1Proj T0, U) ≃ₗ[Γ(family a1Proj T0, U)]
      Γ(family.const a1Proj T0 (unitM A1), U) :=
    (unitSecEquiv (family a1Proj T0) U.1).symm ≪≫ₗ
      LinearEquiv.ofBijective (appLinear eConst.hom U.1)
        (ConcreteCategory.bijective_of_isIso (eConst.hom.app U.1))
  have key : ∀ I : Ideal Γ(family a1Proj T0, U),
      I • (⊤ : Submodule Γ(family a1Proj T0, U) Γ(family.const a1Proj T0 (unitM A1), U)) =
        Submodule.map e.toLinearMap I := fun I ↦ by
    rw [← LinearEquiv.range e, LinearMap.range_eq_map, ← Submodule.map_smul'',
      Ideal.smul_eq_mul, Ideal.mul_top]
  have hxy : Submodule.map e.toLinearMap ((Dx j).ideal U) =
      Submodule.map e.toLinearMap ((Dy j).ideal U) := by
    rw [← key, ← key]; exact (hx j U).symm.trans (hy j U)
  exact Submodule.map_injective_of_injective e.injective hxy

/-- For a string of length two, `D_2 = D'_2 + D_1` (product of ideals).
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
theorem divisorChain_last_mul {d : Fin 2 → ℕ} (c : DivisorChain p T d) :
    c.last * c.div ⟨0, two_pos⟩ = c.div ⟨1, one_lt_two⟩ := by
  rw [DivisorChain.last, dif_pos two_pos]
  exact (c.div_succ 0 one_lt_two).symm

/-- For the empty string, `D'_0 = 0`, the empty divisor (ideal `⊤`).
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
theorem divisorChain_last_empty {d : Fin 0 → ℕ} (c : DivisorChain p T d) : c.last = ⊤ := by
  rw [DivisorChain.last, dif_neg (lt_irrefl 0)]

/-- For a string of length two, `D_2 = D'_1 + D'_2 ≥ 2 D'_1`, as `D'_2 - D'_1` is effective.
Catalogue: rt-con-stack-dp-k-1-projection-k-1. -/
theorem divisorChain_div_le {d : Fin 2 → ℕ} (c : DivisorChain p T d) :
    c.div ⟨1, one_lt_two⟩ ≤ c.diff ⟨0, two_pos⟩ ^ 2 :=
  calc c.div ⟨1, one_lt_two⟩ = c.diff ⟨1, one_lt_two⟩ * c.diff ⟨0, two_pos⟩ :=
        (c.div_succ 0 one_lt_two).trans (congrArg (c.diff ⟨1, one_lt_two⟩ * ·) (c.div_zero two_pos))
    _ ≤ c.diff ⟨0, two_pos⟩ * c.diff ⟨0, two_pos⟩ :=
        mul_le_mul_of_nonneg_right (c.diff_mono 0 one_lt_two) bot_le
    _ = c.diff ⟨0, two_pos⟩ ^ 2 := (sq _).symm

/-- At a point of `^dP'_{k-1}`, `κ̃_k : Ω^{n-k}(D'_k) → M''` is a monomorphism.
Catalogue: rt-con-stack-dp-k-1-projection-k-1. -/
theorem stratumP'_map_mono (x : StratumP' p T ω n k d) : Mono x.of.obj.map := by
  obtain ⟨Q, π, w, h, -⟩ := x.of.property
  exact h.mono_f

/-- `O_Y` on a nonempty scheme is not zero, nor is any line bundle. -/
theorem not_isZero_of_rank_one {Y : Scheme.{u}} [Nonempty Y] {N : Y.Modules}
    (h : IsLocallyFreeWithRank (fun _ ↦ 1) N) : ¬ IsZero N := by
  intro hz
  obtain ⟨V, ι, _, ⟨v, -⟩, ⟨e⟩⟩ := h (Classical.arbitrary Y)
  have hz' : IsZero (N.restrict ι) := by
    rw [IsZero.iff_id_eq_zero]
    refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
    ext x
    exact congrArg (fun f ↦ Scheme.Modules.Hom.app f (ι ''ᵁ U) x) (hz.eq_of_src (𝟙 N) 0)
  have hu : IsZero (unitM V) := hz'.of_iso (unitIsoFree V ≪≫ e.symm)
  have : Nonempty (⊤ : V.Opens) := ⟨⟨v, trivial⟩⟩
  have h1 := congrArg (fun f : unitM V ⟶ unitM V ↦ f.app ⊤ (show Γ(unitM V, ⊤) from (1 : Γ(V, ⊤))))
    (hu.eq_of_src (𝟙 _) 0)
  exact one_ne_zero (α := Γ(V, ⊤)) h1

/-- Over a nonempty `X_T`, a zero map `Ω^b(D'_k) → M''` is never an injective bundle map: the zero
map is allowed in `^dP_k` but excluded from `^dP'_{k-1}`.
Catalogue: rt-con-stack-dp-k-1-projection-k-1. -/
theorem not_isSubbundle_of_map_zero {r m : ℕ} {b : ℤ} [Nonempty (family p T)]
    (x : TwistedMap p T ω r b d) (h0 : x.map = 0) : ¬ x.IsSubbundle m := by
  rintro ⟨Q, π, w, hse, -⟩
  have hm : Mono x.map := hse.mono_f
  rw [h0] at hm
  exact not_isZero_of_rank_one x.line_rank (IsZero.of_mono_zero x.line x.bundle)

/-- In every flag tower the steps `0 → M_{j+1}/M_j → M/M_j → M/M_{j+1} → 0` have `ι j` mono and
`π j` epi.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
theorem flagTower_mono_epi {s : ℕ} {hs : s ≤ k} {b : ℤ} (x : FlagTower p T ω n d s hs b)
    (j : Fin s) : Mono (x.ι j) ∧ Epi (x.π j) :=
  ⟨(x.exact j).mono_f, (x.exact j).epi_g⟩

/-- `Bun'_2` over `𝔸¹_ℚ` is nonempty: `(O², κ_1^* = t e_1^*)`, the `GL_2` point of `Q_2` with `κ_2`
forgotten.
Catalogue: rt-def-drinfeld-compactification-moduli-rank-n-bundles. -/
theorem bunPrime_nonempty : Nonempty (BunPrime a1Proj T0 omegaA1 2) :=
  ⟨PluckerData.forget.obj gl2Point⟩

/-- The graph of `x = 0` is a section of `X_T → T`. -/
theorem graph_snd : graph a1Proj T0 origin ≫ pullback.snd a1Proj T0.hom = 𝟙 T0.left :=
  pullback.lift_snd _ _ _

/-- The graph of `x = 0` is a closed immersion, being a section of `X_T → T`. -/
instance : IsClosedImmersion (graph a1Proj T0 origin) :=
  isClosedImmersion_of_comp_eq_id (pullback.snd a1Proj T0.hom) _ graph_snd

/-- The divisor `[0] ⊂ X_T = 𝔸¹_ℚ`: the image of the graph of `x = 0`. -/
abbrev divZero : (family a1Proj T0).IdealSheafData := (graph a1Proj T0 origin).ker

/-- `[0] → T` is an isomorphism (inverse to the graph onto its image). -/
instance : IsIso (divZero.subschemeι ≫ pullback.snd a1Proj T0.hom) := by
  have h : (graph a1Proj T0 origin).toImage ≫ (divZero.subschemeι ≫ pullback.snd a1Proj T0.hom)
      = 𝟙 _ := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact graph_snd
  have : IsIso ((graph a1Proj T0 origin).toImage ≫
      (divZero.subschemeι ≫ pullback.snd a1Proj T0.hom)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (graph a1Proj T0 origin).toImage _

/-- `O_T → pr_* O_{[0]}`, an isomorphism. -/
abbrev divZeroUnit := SheafOfModules.unitToPushforwardObjUnit
  (divZero.subschemeι ≫ pullback.snd a1Proj T0.hom).toRingCatSheafHom

/-- `O_T → pr_* O_{[0]}` is an isomorphism, as `[0] → T` is. -/
instance : IsIso divZeroUnit := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ConcreteCategory.bijective_of_isIso
    ((divZero.subschemeι ≫ pullback.snd a1Proj T0.hom).app U)

/-- `[0]` has degree `1` over `T`: `[0] → T` is finite and `pr_* O_{[0]} ≅ O_T`. -/
theorem divZero_mem : divZero ∈ effectiveDivisors a1Proj T0 1 :=
  ⟨inferInstance, fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩,
    ⟨Scheme.Modules.restrictFunctorId.app _ ≪≫ (asIso divZeroUnit).symm ≪≫ unitIsoFree _⟩⟩⟩

/-- `t` vanishes at `x = 0`. -/
theorem graph_appTop_coordTT : (graph a1Proj T0 origin).appTop coordTT = 0 := by
  rw [coordTT, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, graph, pullback.lift_fst]
  show (Spec.map ev0).appTop coordT = 0
  rw [coordT, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp only [ev0, ConcreteCategory.hom_ofHom, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    map_zero]

/-- The ideal of `x = 0` in `Γ(X_T, O) = ℚ[t]` is `(t)`. -/
theorem ker_graph_appTop :
    RingHom.ker (graph a1Proj T0 origin).appTop.hom = Ideal.span {coordTT} := by
  apply le_antisymm
  · intro x hx
    have : IsIso (pullback.fst a1Proj T0.hom).appTop :=
      inferInstanceAs (IsIso ((pullback.fst a1Proj T0.hom).app ⊤))
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (pullback.fst a1Proj T0.hom).appTop).2 x
    obtain ⟨f, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv).2 y
    have h0 : Polynomial.eval 0 f = 0 := by
      rw [RingHom.mem_ker, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, graph,
        pullback.lift_fst] at hx
      change (Spec.map ev0).appTop ((Scheme.ΓSpecIso _).inv f) = 0 at hx
      rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
        CommRingCat.comp_apply] at hx
      have := (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv).1 (hx.trans (map_zero _).symm)
      simpa only [ev0, ConcreteCategory.hom_ofHom, Polynomial.coe_evalRingHom] using this
    obtain ⟨g, rfl⟩ : Polynomial.X ∣ f := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h0
    rw [map_mul, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact graph_appTop_coordTT

/-- On every affine `V`, the ideal of `[0]` is generated by `t`. -/
theorem divZero_ideal (V : (family a1Proj T0).affineOpens) :
    divZero.ideal V = Ideal.span {resTop coordTT V} := by
  rw [divZero, Scheme.ker_of_isAffine, ker_graph_appTop,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]

/-- If `g` and `c` are onto, the values `g(s c(v))` span `(s) · N`. -/
theorem span_range_eq_smul_top {A N ι : Type*} [CommRing A] [AddCommGroup N] [Module A N]
    (s : A) (g : A →ₗ[A] N) (hg : Function.Surjective g) (c : ι → A)
    (hc : Function.Surjective c) :
    Submodule.span A (Set.range fun v ↦ g (s * c v)) = Ideal.span {s} • (⊤ : Submodule A N) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    show g (s * c v) ∈ _
    rw [← smul_eq_mul, map_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self s) Submodule.mem_top
  · refine Submodule.smul_le.2 fun r hr n _ ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    obtain ⟨x, rfl⟩ := hg n
    obtain ⟨v, rfl⟩ := hc x
    have : (a * s) • g (c v) = a • g (s * c v) := by
      rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- `t : Ω^b = O ⊠ O_T → O`, the inclusion `Ω^b ⊂ Ω^b([0])`. -/
def tSec : family.const a1Proj T0 (unitM A1) ⟶ unitM (family a1Proj T0) :=
  eConst.inv ≫ smulTop coordTT _

/-- `t : Ω^b → O` is cut out by `[0]`. -/
theorem tSec_cutOut : IsCutOut (fun V ↦ Set.range (tSec.app V)) divZero := by
  rintro ⟨V, hV⟩
  dsimp only
  rw [divZero_ideal ⟨V, hV⟩]
  have : ⇑(tSec.app V) = fun y ↦ (unitSecEquiv _ V).symm.toLinearMap
      (resTop coordTT V * unitSecEquiv _ V (eConst.inv.app V y)) := rfl
  rw [this]
  exact span_range_eq_smul_top _ _ (unitSecEquiv _ V).symm.surjective _
    ((unitSecEquiv _ V).surjective.comp
      ((ConcreteCategory.bijective_of_isIso (eConst.inv.app V)).2))

/-- Divisor data of length one: `D_1 = D'_1 = [0] ∈ X^(1)(T)` on `𝔸¹_ℚ`. -/
def chainZero : DivisorChain a1Proj T0 ![1] where
  div _ := divZero
  div_mem j := by fin_cases j; exact divZero_mem
  diff _ := divZero
  div_zero _ := rfl
  div_succ _ h := absurd h (by omega)
  diff_mono _ h := absurd h (by omega)

/-- `D'_1 = [0]`. -/
theorem chainZero_last : chainZero.last = divZero := by
  rw [DivisorChain.last, dif_pos Nat.zero_lt_one]
  rfl

/-- `e_2^* e_1 = 0`. -/
theorem basisVec_zero_coordProj_one (Y : Scheme.{u}) : basisVec Y 0 ≫ coordProj Y 1 = 0 := by
  rw [basisVec_coordProj]; rfl

/-- `e_1^* e_1 = 1`. -/
theorem basisVec_zero_coordProj_zero (Y : Scheme.{u}) : basisVec Y 0 ≫ coordProj Y 0 = 𝟙 _ := by
  rw [basisVec_coordProj]; rfl

/-- `e_1 e_1^* + e_2 e_2^* = 1` on `O²`. -/
theorem coordProj_basisVec_sum (Y : Scheme.{u}) :
    coordProj Y 0 ≫ basisVec Y 0 + coordProj Y 1 ≫ basisVec Y 1 = 𝟙 _ := by
  refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _) _ _ fun ⟨j⟩ ↦ ?_
  rw [SheafOfModules.freeCofan_inj]
  change basisVec Y j ≫ _ = basisVec Y j ≫ _
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, basisVec_coordProj,
    basisVec_coordProj, Category.comp_id]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Category.id_comp,
    zero_ne_one, one_ne_zero, zero_comp, add_zero, zero_add]

/-- The point of `^{(1)}P_1` for `n = 3` over `𝔸¹_ℚ`: `D_1 = [0]`, `M' = O²` of rank `n - k = 2`,
`N = O ≅ Ω^1([0])` with `t : Ω^1 = O ↪ O` cut out by `[0]`, and `e_2 : N → M'`. -/
def twistedPoint : TwistedMap a1Proj T0 omegaA1 2 1 ![1] where
  chain := chainZero
  bundle := freeTwo _
  bundle_rank := freeTwo_rank _
  line := unitM _
  line_rank := unitM_rank _
  sec := tSec
  sec_cut := by
    show IsCutOut _ chainZero.last
    rw [chainZero_last]
    exact tSec_cutOut
  map := basisVec _ 1

/-- `M/M_0 = O²`, `M/M_1 = O`. -/
def flagQuot : Fin 2 → (family a1Proj T0).Modules := ![freeTwo _, unitM _]

/-- `M_1/M_0 = O ↪ O²`, `e_1`. -/
def flagι : ∀ j : Fin 1, unitM (family a1Proj T0) ⟶ flagQuot j.castSucc
  | ⟨0, _⟩ => basisVec _ 0
  | ⟨_ + 1, h⟩ => absurd h (by omega)

/-- `O² ↠ O = M/M_1`, `e_2^*`. -/
def flagπ : ∀ j : Fin 1, flagQuot j.castSucc ⟶ flagQuot j.succ
  | ⟨0, _⟩ => coordProj _ 1
  | ⟨_ + 1, h⟩ => absurd h (by omega)

/-- `M/M_i` has rank `2 - i`. -/
theorem flagQuot_rank : ∀ i : Fin 2, IsLocallyFreeWithRank (fun _ ↦ 2 - (i : ℕ)) (flagQuot i)
  | ⟨0, _⟩ => freeTwo_rank _
  | ⟨1, _⟩ => unitM_rank _
  | ⟨_ + 2, h⟩ => absurd h (by omega)

/-- `e_2^* e_1 = 0`. -/
theorem flag_zero : ∀ j : Fin 1, flagι j ≫ flagπ j = 0
  | ⟨0, _⟩ => basisVec_zero_coordProj_one _
  | ⟨_ + 1, h⟩ => absurd h (by omega)

/-- `0 → O e_1 → O² → O → 0` is split: retraction `e_1^*`, section `e_2`. -/
def flagSplitting (Y : Scheme.{u}) :
    (ShortComplex.mk (basisVec Y 0) (coordProj Y 1) (basisVec_zero_coordProj_one Y)).Splitting where
  r := coordProj Y 0
  s := basisVec Y 1
  f_r := basisVec_zero_coordProj_zero Y
  s_g := basisVec_one_coordProj_one Y
  id := coordProj_basisVec_sum Y

/-- `0 → M_1 → M → M/M_1 → 0` is short exact. -/
theorem flag_exact : ∀ j : Fin 1, (ShortComplex.mk (flagι j) (flagπ j) (flag_zero j)).ShortExact
  | ⟨0, _⟩ => (flagSplitting _).shortExact
  | ⟨_ + 1, h⟩ => absurd h (by omega)

/-- The point of `^{(1)}Q'_{2,ex}` (flag form) for `n = 2` over `𝔸¹_ℚ`: `M = O²`, `M_1 = O e_1`
with `t : Ω^1 = O ↪ M_1 = Ω^1([0])` cut out by `D'_1 = [0]`, `M/M_1 = O`, and
`κ̃'_2 = 1 : Ω^0([0]) = N → M/M_1`. -/
def flagPoint : FlagTower a1Proj T0 omegaA1 2 ![1] 1 le_rfl ((2 : ℤ) - 1 - 1) where
  chain := chainZero
  quot := flagQuot
  quot_rank := flagQuot_rank
  gr _ := unitM _
  gr_rank _ := unitM_rank _
  grSec _ := tSec
  grSec_cut _ := tSec_cutOut
  ι := flagι
  π := flagπ
  zero := flag_zero
  exact := flag_exact
  line := unitM _
  line_rank := unitM_rank _
  sec := tSec
  sec_cut := by
    show IsCutOut _ chainZero.last
    rw [chainZero_last]
    exact tSec_cutOut
  map := 𝟙 (unitM _)

/-- `^{(1)}P_1` for `n = 3` over `𝔸¹_ℚ` is nonempty: `(M' = O², t : Ω ↪ O = Ω([0]), e_2)`.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
theorem stratumP_nonempty : Nonempty (StratumP a1Proj T0 omegaA1 3 1 ![1]) := ⟨⟨twistedPoint⟩⟩

/-- `^dP_k` allows any map, not only injective ones: `^{(1)}P_1` has a point with map `0`.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
theorem stratumP_zero_map : ∃ x : StratumP a1Proj T0 omegaA1 3 1 ![1], x.of.map = 0 :=
  ⟨⟨{ twistedPoint with map := 0 }⟩, rfl⟩

/-- `φ_1` sends the flag `O e_1 ⊂ O²` with `κ̃'_2 = 1` to `(M/M_1 = O, 1 : O → O)`, whose map is an
isomorphism.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
theorem stratumP_proj_flagPoint_isIso :
    IsIso (StratumP.proj.obj (⟨flagPoint⟩ : FlagStratumEx a1Proj T0 omegaA1 2 1 ![1])).of.map := by
  show IsIso (𝟙 _)
  infer_instance

/-- The point of `^{(1)}Q'_1` (flag form, no steps) for `n = 2` over `𝔸¹_ℚ`: `M = O²`,
`N = O ≅ Ω([0])` with `t : Ω ↪ N`, and `e_1 : N ↪ O²` with quotient `e_2^* : O² ↠ O` of rank `1`. -/
def flagStratumPoint : FlagStratum a1Proj T0 omegaA1 2 1 ![1] :=
  ⟨⟨{ chain := chainZero
      quot := fun _ ↦ freeTwo _
      quot_rank := fun
        | ⟨0, _⟩ => freeTwo_rank _
        | ⟨_ + 1, h⟩ => absurd h (by omega)
      gr := Fin.elim0
      gr_rank := fun j ↦ j.elim0
      grSec := fun j ↦ j.elim0
      grSec_cut := fun j ↦ j.elim0
      ι := fun j ↦ j.elim0
      π := fun j ↦ j.elim0
      zero := fun j ↦ j.elim0
      exact := fun j ↦ j.elim0
      line := unitM _
      line_rank := unitM_rank _
      sec := tSec
      sec_cut := by
        show IsCutOut _ chainZero.last
        rw [chainZero_last]
        exact tSec_cutOut
      map := basisVec _ 0 },
    ⟨unitM _, coordProj _ 1, basisVec_zero_coordProj_one _, (flagSplitting _).shortExact,
      unitM_rank _⟩⟩⟩

/-- `φ'_0` sends the point `(O², e_1 : Ω([0]) ↪ O²)` of `^{(1)}Q'_1` to the point of `^{(1)}P'_0`
with `κ̃_1 = e_1 : O → O²`.
Catalogue: rt-con-stack-dp-k-1-projection-k-1. -/
theorem stratumP'_proj_flagStratumPoint :
    (StratumP'.proj.obj flagStratumPoint).of.obj.map = basisVec (family a1Proj T0) 0 := rfl

/-- The Plücker relations are homogeneous in each pair `(κ_a, κ_b)`: rescaling each `κ_i^*` by a
scalar `c_i` keeps them. -/
theorem isPlucker_smul {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {N : ℕ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] {k : ℕ}
    {x : ∀ i, 0 < i → i ≤ k → E [⋀^Fin i]→ₗ[R] N i} (hx : AlternatingMap.IsPlucker k x)
    (c : ℕ → R) : AlternatingMap.IsPlucker k fun i hi hk ↦ c i • x i hi hk := by
  intro a b hb hba ha m hm hm0 v w
  simp only [AlternatingMap.smul_apply, ← smul_tmul', tmul_smul]
  rw [hx a b hb hba ha m hm hm0 v w, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp only [smul_zero]

/-- `s|_⊤ = s`. -/
theorem resTop_top {Y : Scheme.{u}} (s : Γ(Y, ⊤)) : resTop s ⊤ = s := by
  rw [resTop, show (homOfLE (le_refl (⊤ : Y.Opens))).op = 𝟙 _ from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id]
  rfl

/-- `t ∉ (t²)` in `Γ(X_T, O) = ℚ[t]`. -/
theorem coordTT_not_mem_span_sq : coordTT ∉ Ideal.span {coordTT * coordTT} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have : IsIso (pullback.fst a1Proj T0.hom).appTop :=
    inferInstanceAs (IsIso ((pullback.fst a1Proj T0.hom).app ⊤))
  let ψ : Polynomial ℚ →+* Γ(family a1Proj T0, ⊤) := (pullback.fst a1Proj T0.hom).appTop.hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv.hom
  have hψ : Function.Bijective ψ :=
    (ConcreteCategory.bijective_of_isIso (pullback.fst a1Proj T0.hom).appTop).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv)
  have hX : ψ Polynomial.X = coordTT := rfl
  obtain ⟨q, rfl⟩ := hψ.2 c
  rw [← hX, ← map_mul, ← map_mul] at hc
  have h0 : q * (Polynomial.X * Polynomial.X) = Polynomial.X := hψ.1 hc
  have h1 : Polynomial.X * (q * Polynomial.X) = Polynomial.X * 1 := by
    linear_combination h0
  have h2 := congrArg (Polynomial.eval 0) (mul_left_cancel₀ Polynomial.X_ne_zero h1)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_zero, Polynomial.eval_one,
    zero_ne_one] at h2

/-- `e : O ≅ Ω^⋯ ⊠ O_T` on sections, as a `Γ(X_T, O)`-linear map from the ring of sections. -/
abbrev eSec (V : (family a1Proj T0).Opens) :
    Γ(family a1Proj T0, V) →ₗ[Γ(family a1Proj T0, V)] Γ(family.const a1Proj T0 (unitM A1), V) :=
  appLinear eConst.hom V ∘ₗ (unitSecEquiv _ V).symm.toLinearMap

/-- `e` is onto on sections. -/
theorem eSec_surjective (V : (family a1Proj T0).Opens) : Function.Surjective (eSec V) :=
  fun y ↦ ⟨unitSecEquiv _ V (eConst.inv.app V y), iso_app_inv_hom eConst V y⟩

/-- `κ_1^* = t e_1^*` on `O²` is cut out by `[0]`: its values span `t · O`. -/
theorem flagKappa_one_cutOut (hi : 0 < 1) (hk : 1 ≤ 2) :
    IsCutOut (fun V ↦ Set.range ((flagKappa coordTT eConst 1 hi hk).app V)) divZero := by
  rintro ⟨V, hV⟩
  dsimp only
  rw [divZero_ideal ⟨V, hV⟩]
  have : ⇑((flagKappa coordTT eConst 1 hi hk).app V) =
      fun v ↦ eSec V (resTop coordTT V * coordLin _ 0 V (v 0)) := rfl
  rw [this]
  exact span_range_eq_smul_top _ _ (eSec_surjective V) _ fun a ↦
    ⟨fun _ ↦ pairSection V ((unitSecEquiv _ V).symm a) 0,
      by simp only [coordLin, appLinear, Fin.isValue, LinearMap.coe_comp, LinearEquiv.coe_coe,
        LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, coordProj_zero_pairSection,
        LinearEquiv.apply_symm_apply]⟩

/-- `κ_1^* = t e_1^*`, `κ_2^* = t² (e_1^* ∧ e_2^*)` on `O²` over `𝔸¹_ℚ`: `κ_i^* = t^i (⋯)`. -/
def flagKappaPow (i : ℕ) (hi : 0 < i) (hk : i ≤ 2) :
    (freeTwo (family a1Proj T0)).AlternatingHom (gl2Target i) i :=
  flagKappa (coordTT ^ i) eConst i hi hk

/-- `κ_1^* = t e_1^*`. -/
theorem flagKappaPow_one (hi : 0 < 1) (hk : 1 ≤ 2) :
    flagKappaPow 1 hi hk = flagKappa coordTT eConst 1 hi hk := by
  rw [flagKappaPow, pow_one]

/-- The forms `t^i (⋯)` satisfy the Plücker relations. -/
theorem isPlucker_flagKappaPow (V : (family a1Proj T0).Opens) :
    AlternatingMap.IsPlucker (N := fun i ↦ Γ(gl2Target i, V)) 2
      fun i hi hk ↦ (flagKappaPow i hi hk).app V := by
  have h : ∀ i hi hk, flagForms (resTop (coordTT ^ i) V) (coordLin _ 0 V) (coordLin _ 1 V) i hi hk
      = resTop coordTT V ^ i • flagForms 1 (coordLin _ 0 V) (coordLin _ 1 V) i hi hk := by
    intro i hi hk
    rw [resTop, map_pow]
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · simp only [flagForms, smul_smul, mul_one]
    · simp only [flagForms, smul_smul, mul_one]
  show AlternatingMap.IsPlucker 2 fun i hi hk ↦
    (eSec V).compAlternatingMap (flagForms (resTop (coordTT ^ i) V) _ _ i hi hk)
  simp only [h]
  exact isPlucker_map (isPlucker_smul (isPlucker_flagForms 1 _ _) _) fun _ ↦ eSec V

/-- `κ_1^* = t e_1^*` is nonzero on every fibre. -/
theorem flagKappaPow_one_nonzero (hi : 0 < 1) (hk : 1 ≤ 2) :
    (flagKappaPow 1 hi hk).IsFibrewiseNonzero (pullback.snd a1Proj T0.hom) := by
  rw [flagKappaPow_one]
  exact gl2Point.nonzero 1 hi hk

/-- `κ_1^* = t e_1^*` is cut out by `[0]`. -/
theorem flagKappaPow_one_cutOut (hi : 0 < 1) (hk : 1 ≤ 2) :
    IsCutOut (fun V ↦ Set.range ((flagKappaPow 1 hi hk).app V)) divZero := by
  rw [flagKappaPow_one]
  exact flagKappa_one_cutOut hi hk

/-- `e(a z) ∈ I · (Ω^⋯ ⊠ O_T)` for `a ∈ I`. -/
theorem eSec_mul_mem {V : (family a1Proj T0).Opens} (I : Ideal Γ(family a1Proj T0, V))
    {a : Γ(family a1Proj T0, V)} (ha : a ∈ I) (z : Γ(family a1Proj T0, V)) :
    eSec V (a * z) ∈ I • (⊤ : Submodule Γ(family a1Proj T0, V) _) := by
  rw [← smul_eq_mul a z, map_smul]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

/-- The values of `κ_2^* = t² (e_1^* ∧ e_2^*)` lie in `I · (Ω^⋯ ⊠ O_T)` whenever `t² ∈ I`. -/
theorem flagKappaPow_two_mem (hi : 0 < 2) (hk : 2 ≤ 2) {V : (family a1Proj T0).Opens}
    (I : Ideal Γ(family a1Proj T0, V)) (hI : resTop coordTT V * resTop coordTT V ∈ I)
    (v : Fin 2 → Γ(freeTwo (family a1Proj T0), V)) :
    (flagKappaPow 2 hi hk).app V v ∈ I • (⊤ : Submodule Γ(family a1Proj T0, V) _) := by
  show eSec V (flagForms (resTop (coordTT ^ 2) V) (coordLin _ 0 V) (coordLin _ 1 V) 2 hi hk v) ∈ _
  rw [flagForms_two_apply]
  refine eSec_mul_mem I ?_ _
  rw [resTop, map_pow, sq]
  exact hI

/-- The Plücker form of `flagPoint`, a point of `^{(1)}Q'_{2,ex}` for `n = 2` over `𝔸¹_ℚ`:
`E = O²`, `κ_1^* = t e_1^*` cut out by `D_1 = D'_1 = [0]`, `κ_2^* = t² (e_1^* ∧ e_2^*)`, whose
values lie in `I_{D_1} I_{D'_1} = (t²)`. -/
def flagPointPlucker : PluckerStratumPrimeEx a1Proj T0 omegaA1 2 ![1] where
  dual := freeTwo _
  dual_rank := freeTwo_rank _
  kappa := flagKappaPow
  nonzero i hi hk := by
    obtain rfl : i = 1 := by omega
    exact flagKappaPow_one_nonzero hi _
  plucker V _ := isPlucker_flagKappaPow V
  chain := chainZero
  cutOut j := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact flagKappaPow_one_cutOut _ _
  factor V v := by
    rw [dif_pos Nat.zero_lt_one, chainZero_last, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    refine flagKappaPow_two_mem _ _ _ ?_ v
    change _ ∈ divZero.ideal V * divZero.ideal V
    rw [divZero_ideal, Ideal.span_singleton_mul_span_singleton]
    exact Ideal.mem_span_singleton_self _

/-- The point `(O², κ_1^* = t e_1^*, κ_2^* = t² (e_1^* ∧ e_2^*))` of `Q_{2,ex}` for `n = 2` over
`𝔸¹_ℚ`, with no divisor data. -/
def flagExPoint : InterpolatingQEx a1Proj T0 omegaA1 2 2 where
  dual := freeTwo _
  dual_rank := freeTwo_rank _
  kappa := flagKappaPow
  nonzero i hi hk := by
    obtain rfl : i = 1 := by omega
    exact flagKappaPow_one_nonzero hi _
  plucker V _ := isPlucker_flagKappaPow V

/-- The Plücker data of the flag `O e_1 ⊂ O²` (`flagPoint`), `κ_1^* = t e_1^*`,
`κ_2^* = t² (e_1^* ∧ e_2^*)` with `D_1 = [0]`, is a point of `^{(1)}Q'_{2,ex}` for `n = 2` over
`𝔸¹_ℚ`.
Catalogue: rt-def-closed-substack-dq-k-1-ex-effective-divisor-difference-type. -/
theorem pluckerStratumPrimeEx_flagPoint :
    ∃ x : PluckerStratumPrimeEx a1Proj T0 omegaA1 2 ![1], x.toPluckerDataEx = flagExPoint ∧
      x.chain = chainZero :=
  ⟨flagPointPlucker, rfl, rfl⟩

/-- The `GL_2` point `(O², t e_1^*, t (e_1^* ∧ e_2^*))` of `Q_{2,ex}` with `D_1 = D'_1 = [0]` is
not in `^{(1)}Q'_{2,ex}`: `κ̃_2` does not factor through `Ω^0([0])`, as `t · det ∉ (t²)`.
Catalogue: rt-def-closed-substack-dq-k-1-ex-effective-divisor-difference-type. -/
theorem not_pluckerStratumPrimeEx_gl2 :
    ¬ ∃ x : PluckerStratumPrimeEx a1Proj T0 omegaA1 2 ![1],
      x.toPluckerDataEx = PluckerData.toEx.obj gl2Point ∧ x.chain = chainZero := by
  rintro ⟨⟨q, c, hcut, hf⟩, hq, hc⟩
  change q = _ at hq
  change c = _ at hc
  clear hcut
  subst hq hc
  let v : Fin 2 → Γ(freeTwo (family a1Proj T0), ⊤) :=
    ![pairSection _ ((unitSecEquiv _ _).symm 1) 0, pairSection _ 0 ((unitSecEquiv _ _).symm 1)]
  have h0 := hf ⟨⊤, isAffineOpen_top _⟩ v
  have h := map_mem_smul_top ((unitSecEquiv _ ⊤).toLinearMap ∘ₗ appLinear eConst.inv ⊤) _ h0
  change unitSecEquiv _ ⊤ (eConst.inv.app ⊤ (eConst.hom.app ⊤ ((unitSecEquiv _ ⊤).symm
    (flagForms (resTop coordTT ⊤) (coordLin _ 0 ⊤) (coordLin _ 1 ⊤) 2 two_pos le_rfl v)))) ∈ _ at h
  have e1 : ∀ y, eConst.inv.app ⊤ (eConst.hom.app ⊤ y) = y := iso_app_inv_hom eConst.symm ⊤
  have e2 : ∀ j, chainZero.div j = divZero := fun _ ↦ rfl
  rw [e1, LinearEquiv.apply_symm_apply, flagForms_two_apply, dif_pos (Nat.succ_pos 0),
    chainZero_last] at h
  simp only [v, coordLin, appLinear, LinearMap.coe_comp, LinearEquiv.coe_coe, LinearMap.coe_mk,
    AddHom.coe_mk, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    coordProj_zero_pairSection, coordProj_one_pairSection, map_zero, mul_zero, sub_zero,
    LinearEquiv.apply_symm_apply, mul_one, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, e2,
    divZero_ideal, Ideal.span_singleton_mul_span_singleton, Ideal.smul_eq_mul, Ideal.mul_top,
    resTop_top] at h
  exact coordTT_not_mem_span_sq h

/-- For the empty string (`k = 0`) the condition is vacuous: `D_0 = D'_0 = 0` (ideal `⊤`), so every
point of `Q_{1,ex}` is a point of `^{()}Q'_{1,ex}`, i.e. `^{()}Q'_{1,ex} = Q_{1,ex}`.
Catalogue: rt-def-closed-substack-dq-k-1-ex-effective-divisor-difference-type. -/
theorem pluckerStratumPrimeEx_elim0 (q : InterpolatingQEx p T ω n 1) :
    ∃ x : PluckerStratumPrimeEx p T ω n (Fin.elim0 : Fin 0 → ℕ), x.toPluckerDataEx = q := by
  refine ⟨⟨q, ⟨Fin.elim0, fun j ↦ j.elim0, Fin.elim0, fun h ↦ absurd h (lt_irrefl 0),
    fun _ h ↦ absurd h (by omega), fun _ h ↦ absurd h (by omega)⟩, fun j ↦ j.elim0,
    fun V v ↦ ?_⟩, rfl⟩
  rw [dif_neg (lt_irrefl 0), DivisorChain.last, dif_neg (lt_irrefl 0),
    Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_top, Pi.mul_apply, Pi.top_apply,
    Ideal.top_mul, Submodule.top_smul]
  exact Submodule.mem_top

/-- The Plücker form of `flagStratumPoint`, a point of `^{(1)}Q'_1` for `n = 2` over `𝔸¹_ℚ`:
`(O², κ_1^* = t e_1^*)` with `D_1 = D'_1 = [0]`. -/
def flagStratumPlucker : PluckerStratumPrime a1Proj T0 omegaA1 2 ![1] where
  toPluckerData := PluckerData.forget.obj gl2Point
  divisor _ := divZero
  divisor_mem j := by fin_cases j; exact divZero_mem
  cutOut j := by fin_cases j; exact flagKappa_one_cutOut _ _
  chain := chainZero
  chain_div := rfl

/-- The Plücker form `(O², κ_1^* = t e_1^*)`, `D_1 = [0]`, of the flag-form point `flagStratumPoint`
is a point of `^{(1)}Q'_1` for `n = 2` over `𝔸¹_ℚ`, lying over the `Bun'_2` point of `Q_1`.
Catalogue: rt-def-closed-substack-dq-k. -/
theorem pluckerStratumPrime_flagStratumPoint :
    ∃ x : PluckerStratumPrime a1Proj T0 omegaA1 2 ![1], x.chain = chainZero ∧
      PluckerStratumPrime.toQ.obj x = PluckerData.forget.obj gl2Point :=
  ⟨flagStratumPlucker, rfl, rfl⟩

/-- A point of `^{(1,1)}Q_2` with `D_1 = D_2 = [0]` (such as the `GL_2` point
`(O², t e_1^*, t (e_1^* ∧ e_2^*))`) is not in `^{(1,1)}Q'_2`: `D'_1 = [0]`, `D'_2 = 0`, and
`D'_2 - D'_1` is not effective (`D_2 ≥ 2 D'_1` fails, as `t ∉ (t²)`).
Catalogue: rt-def-closed-substack-dq-k. -/
theorem not_pluckerStratumPrime_divZero :
    ¬ ∃ x : PluckerStratumPrime a1Proj T0 omegaA1 2 ![1, 1], x.divisor = fun _ ↦ divZero := by
  rintro ⟨x, hx⟩
  have hc : x.chain.div = fun _ ↦ divZero := x.chain_div.trans hx
  have h := divisorChain_div_le x.chain
  rw [← x.chain.div_zero two_pos, hc, sq] at h
  have h1 := Scheme.IdealSheafData.le_def.1 h ⟨⊤, isAffineOpen_top _⟩
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, divZero_ideal,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_span_singleton] at h1
  rw [resTop_top] at h1
  exact coordTT_not_mem_span_sq (Ideal.mem_span_singleton.2 h1)

/-- For a string of length one (`k = 1`) the chain conditions are vacuous (`D'_1 = D_1`), so every
point of `^{(d)}Q_1` is a point of `^{(d)}Q'_1`, i.e. `^{(d)}Q'_1 = ^{(d)}Q_1`.
Catalogue: rt-def-closed-substack-dq-k. -/
theorem pluckerStratumPrime_one (d₁ : ℕ) (y : PluckerStratum p T ω n ![d₁]) :
    ∃ x : PluckerStratumPrime p T ω n ![d₁], x.toPluckerStratum = y :=
  ⟨⟨y, ⟨y.divisor, y.divisor_mem, y.divisor, fun _ ↦ rfl, fun _ h ↦ absurd h (by omega),
    fun _ h ↦ absurd h (by omega)⟩, rfl⟩, rfl⟩

end QTowerSanity

