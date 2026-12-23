import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTowerLocal
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTower.Sanity

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon AlgebraicGeometry.Drinfeld
  DrinfeldCompactificationSanity QTowerSanity

namespace QTowerLocalSanity

/-- The constant family at the `S`-point `0` is the graph of `0`. -/
theorem constGraph_origin : constGraph a1Proj T0 origin = graph a1Proj T0 origin := by
  rw [constGraph]
  congr 1

/-- The graph of `0` lies in `[0]`. -/
theorem graph_origin_mem_support (t : T0.left) : graph a1Proj T0 origin t ∈ divZero.support :=
  Scheme.Hom.range_subset_ker_support _ ⟨t, rfl⟩

/-- Over `𝔸¹_ℚ`, if `κ` is cut out by `D` and does not vanish along `s`, then `D` misses `s`. -/
theorem not_mem_support_of_cutOut {E : (family a1Proj T0).Modules} {i : ℕ}
    {κ : E.AlternatingHom (family.const a1Proj T0 (unitM A1)) i}
    {D : (family a1Proj T0).IdealSheafData} (hcut : IsCutOut (fun V ↦ Set.range (κ.app V)) D)
    {s : T0.left ⟶ family a1Proj T0} (hκ : κ.IsNonvanishingAt s) (t : T0.left) :
    s t ∉ D.support := by
  obtain ⟨U, hU, hspan⟩ := hκ t
  obtain ⟨V, hV, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 (family a1Proj T0).isBasis_affineOpens hU
  let e : Γ(family a1Proj T0, V) ≃ₗ[Γ(family a1Proj T0, V)]
      Γ(family.const a1Proj T0 (unitM A1), V) :=
    (unitSecEquiv (family a1Proj T0) V).symm ≪≫ₗ
      LinearEquiv.ofBijective (appLinear eConst.hom V)
        (ConcreteCategory.bijective_of_isIso (eConst.hom.app V))
  have key : D.ideal ⟨V, hV⟩ • (⊤ : Submodule Γ(family a1Proj T0, V)
      Γ(family.const a1Proj T0 (unitM A1), V)) = Submodule.map e.toLinearMap (D.ideal ⟨V, hV⟩) := by
    rw [← LinearEquiv.range e, LinearMap.range_eq_map, ← Submodule.map_smul'', Ideal.smul_eq_mul,
      Ideal.mul_top]
  have htop : D.ideal ⟨V, hV⟩ = ⊤ := by
    refine Submodule.map_injective_of_injective e.injective ?_
    rw [← key, ← hcut ⟨V, hV⟩, hspan V hVU hV, Submodule.map_top, LinearEquiv.range]
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hxV, htop,
    Scheme.mem_zeroLocus_iff]
  exact fun h ↦ h 1 Submodule.mem_top (by rw [Scheme.basicOpen_one]; exact hxV)

/-- A form cut out by `[0]` vanishes at `0`. -/
theorem not_isNonvanishingAt_of_cutOut {E : (family a1Proj T0).Modules} {i : ℕ}
    {κ : E.AlternatingHom (family.const a1Proj T0 (unitM A1)) i}
    (hcut : IsCutOut (fun V ↦ Set.range (κ.app V)) divZero) :
    ¬ κ.IsNonvanishingAt (constGraph a1Proj T0 origin) := fun h ↦ by
  rw [constGraph_origin] at h
  exact not_mem_support_of_cutOut hcut h default (graph_origin_mem_support default)

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {ω : X.CharacterLineBundles ℤ}
  {y : Over.mk (𝟙 S) ⟶ Over.mk p} {n : ℕ}

/-- The point `(O², κ_1^* = t e_1^*)` of `Bun'_2 = Q_1` over `𝔸¹_ℚ` is not in `Q_1^0`: `κ_1`
vanishes at `0` (it is nonzero on the fibre, at `t ≠ 0`).
Catalogue: rt-def-open-substack-q-k-y-induced-flag-formal-disk. -/
theorem not_interpolatingQAt_gl2 :
    ¬ ∃ z : InterpolatingQAt a1Proj T0 omegaA1 origin 2 1,
      z.obj = PluckerData.forget.obj gl2Point := by
  rintro ⟨⟨q, hq⟩, h⟩
  change q = _ at h
  subst h
  exact not_isNonvanishingAt_of_cutOut (flagKappa_one_cutOut one_pos (by norm_num))
    (hq 1 one_pos le_rfl)

/-- The point `(O, κ_1 = 1)` of `Q_1` for `GL_1` over `𝔸¹_ℚ` lies in `Q_1^y` for every `y`.
Catalogue: rt-def-open-substack-q-k-y-induced-flag-formal-disk. -/
theorem linePoint_interpolatingQAt (y : Over.mk (𝟙 S0) ⟶ Over.mk a1Proj) :
    ∃ z : InterpolatingQAt a1Proj T0 omegaA1 y 1 1, z.obj = linePoint a1Proj T0
      (fun i ↦ family.const a1Proj T0 (omegaA1.line (-(pluckerDegree 1 i : ℤ)))) eConst := by
  refine ⟨⟨_, fun i hi hk ↦ ?_⟩, rfl⟩
  obtain rfl : i = 1 := by omega
  show (lineKappa eConst).IsNonvanishingAt (constGraph a1Proj T0 y)
  intro t
  exact ⟨⊤, by simp only [Over.mk_left, TopologicalSpace.Opens.mem_top],
    fun V _ _ ↦ eq_top_iff.2 fun x _ ↦ Submodule.subset_span ⟨fun _ ↦ eConst.inv.app V x,
      by simp only [lineKappa, appLinear, idForm, Fin.isValue, LinearMap.compAlternatingMap_apply,
        AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_coe, id_eq, LinearMap.coe_mk,
        AddHom.coe_mk, iso_app_inv_hom]⟩⟩

/-- `Q_0^y = Q_0`: with no `κ`, every point of `Bun_n` avoids `y`.
Catalogue: rt-def-open-substack-q-k-y-induced-flag-formal-disk. -/
theorem interpolatingQAt_zero (q : InterpolatingQ p T ω n 0) :
    ∃ z : InterpolatingQAt p T ω y n 0, z.obj = q :=
  ⟨⟨q, fun _ _ hk ↦ absurd hk (by omega)⟩, rfl⟩

/-- `Q^y_{1,ex} = Q_{1,ex}`: only `κ_1, …, κ_k` must not vanish at `y`, so for `k = 0` the map
`κ_1` may vanish anywhere.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
theorem interpolatingQExAt_zero (q : InterpolatingQEx p T ω n 1) :
    ∃ z : InterpolatingQExAt p T ω y n 0, z.obj = q :=
  ⟨⟨q, fun _ _ hk ↦ absurd hk (by omega)⟩, rfl⟩

/-- The point `(O², t e_1^*, t² det)` of `Q_{2,ex}` over `𝔸¹_ℚ` is not in `Q^0_{2,ex}`.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
theorem not_interpolatingQExAt_flagExPoint :
    ¬ ∃ z : InterpolatingQExAt a1Proj T0 omegaA1 origin 2 1, z.obj = flagExPoint := by
  rintro ⟨⟨q, hq⟩, h⟩
  change q = _ at h
  subst h
  exact not_isNonvanishingAt_of_cutOut (flagKappaPow_one_cutOut one_pos (by norm_num))
    (hq 1 one_pos le_rfl)

/-- The point `(O², t e_1^*)`, `D_1 = [0]`, of `^{(1)}Q_1` over `𝔸¹_ℚ` is not in `^{(1)}Q_1^0`.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
theorem not_pluckerStratumAt_flagStratumPlucker :
    ¬ ∃ z : PluckerStratumAt a1Proj T0 omegaA1 origin 2 ![1],
      z.obj = flagStratumPlucker.toPluckerStratum := by
  rintro ⟨⟨q, hq⟩, h⟩
  change q = _ at h
  subst h
  exact not_isNonvanishingAt_of_cutOut (flagKappa_one_cutOut one_pos (by norm_num))
    (hq 1 one_pos le_rfl)

/-- Over `𝔸¹_ℚ`, the divisors `D_j` of a point of `^dQ_k^0` avoid `0`: `(D_i) ∈ (X - 0)^(d)`.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
theorem pluckerStratumAt_divisor_avoids {n k : ℕ} {d : Fin k → ℕ}
    (x : PluckerStratumAt a1Proj T0 omegaA1 origin n d) (j : Fin k) (t : T0.left) :
    graph a1Proj T0 origin t ∉ (x.obj.divisor j).support := by
  have h := x.property (j + 1) (Nat.succ_pos j) j.isLt
  rw [constGraph_origin] at h
  exact not_mem_support_of_cutOut (x.obj.cutOut j) h t

/-- `^{()}Q_0^y = ^{()}Q_0`: for the empty string there is no `κ` and no condition at `y`.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
theorem pluckerStratumAt_elim0 (x : PluckerStratum p T ω n (Fin.elim0 : Fin 0 → ℕ)) :
    ∃ z : PluckerStratumAt p T ω y n (Fin.elim0 : Fin 0 → ℕ), z.obj = x :=
  ⟨⟨x, fun _ _ hk ↦ absurd hk (by omega)⟩, rfl⟩

/-- The point `(O, κ_1 = 1)` of `Q_1` (`n = 1`) over `𝔸¹_ℚ` with `D_1 = ⊤` (the empty divisor), a
point of `^{(0)}Q_1`. -/
def lineStratumPoint : PluckerStratum a1Proj T0 omegaA1 1 ![0] where
  toPluckerData := linePoint a1Proj T0 _ eConst
  divisor _ := ⊤
  divisor_mem j := by
    obtain rfl := Fin.fin_one_eq_zero j
    exact top_mem_effectiveDivisors_zero _ _
  cutOut j := by
    obtain rfl := Fin.fin_one_eq_zero j
    rintro ⟨V, _⟩
    rw [Scheme.IdealSheafData.ideal_top, Pi.top_apply, Submodule.top_smul]
    show Submodule.span Γ(family a1Proj T0, V) (Set.range ((lineKappa eConst).app V)) = ⊤
    exact eq_top_iff.2 fun x _ ↦ Submodule.subset_span ⟨fun _ ↦ eConst.inv.app V x,
      by simp only [lineKappa, appLinear, idForm, Fin.isValue, LinearMap.compAlternatingMap_apply,
        AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_coe, id_eq, LinearMap.coe_mk,
        AddHom.coe_mk, iso_app_inv_hom]⟩

/-- The point `(O, κ_1 = 1)`, `D_1 = ⊤`, of `^{(0)}Q_1` over `𝔸¹_ℚ` lies in `^{(0)}Q_1^y` for
every `y`.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
theorem lineStratumPoint_pluckerStratumAt (y : Over.mk (𝟙 S0) ⟶ Over.mk a1Proj) :
    ∃ z : PluckerStratumAt a1Proj T0 omegaA1 y 1 ![0], z.obj = lineStratumPoint := by
  obtain ⟨⟨q, hq⟩, hz⟩ := linePoint_interpolatingQAt y
  change q = _ at hz
  subst hz
  exact ⟨⟨lineStratumPoint, hq⟩, rfl⟩

/-- `^{()}Q^y_{1,ex} = Q_{1,ex}`: for the empty string no divisor and no condition on `κ_1`.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
theorem pluckerStratumExAt_elim0 (q : InterpolatingQEx p T ω n 1) :
    ∃ z : PluckerStratumExAt p T ω y n (Fin.elim0 : Fin 0 → ℕ), z.obj = q :=
  ⟨⟨q, ⟨⟨PluckerDataEx.forget.obj q, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩,
    fun _ _ hk ↦ absurd hk (by omega)⟩, rfl⟩, rfl⟩

/-- The point `(O², t e_1^*, t² det)` of `Q_{2,ex}` over `𝔸¹_ℚ` is not in `^{(1)}Q^0_{2,ex}`.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
theorem not_pluckerStratumExAt_flagExPoint :
    ¬ ∃ z : PluckerStratumExAt a1Proj T0 omegaA1 origin 2 ![1], z.obj = flagExPoint := by
  rintro ⟨⟨q, ⟨⟨q', D, hD, hcut⟩, havoid⟩, hz⟩, h⟩
  change q = _ at h
  subst h
  change q' = _ at hz
  subst hz
  exact not_isNonvanishingAt_of_cutOut (flagKappaPow_one_cutOut one_pos (by norm_num))
    (havoid 1 one_pos le_rfl)

/-- The point `(D_1 = [0]; O², t : Ω ↪ Ω([0]), e_2)` of `^{(1)}P_1` (`n = 3`) over `𝔸¹_ℚ` is not
in `^{(1)}P_1^0`: `[0]` meets `0`.
Catalogue: rt-def-y-avoiding-open-substacks-dp-k-y-dq-y-k-1-ex. -/
theorem not_stratumPAt_twistedPoint :
    ¬ ∃ z : StratumPAt a1Proj T0 omegaA1 origin 3 1 ![1], z.obj.of = twistedPoint := by
  rintro ⟨⟨⟨x⟩, hx⟩, h⟩
  change x = twistedPoint at h
  subst h
  exact hx 0 default (by rw [constGraph_origin]; exact graph_origin_mem_support default)

/-- A point of `^dP_k` whose divisors are all empty lies in `^dP_k^y` for every `y`.
Catalogue: rt-def-y-avoiding-open-substacks-dp-k-y-dq-y-k-1-ex. -/
theorem stratumPAt_of_div_top {k : ℕ} {d : Fin k → ℕ} (x : StratumP p T ω n k d)
    (h : ∀ j, x.of.chain.div j = ⊤) : ∃ z : StratumPAt p T ω y n k d, z.obj = x :=
  ⟨⟨x, fun j t hmem ↦ by
    rw [h j, Scheme.IdealSheafData.support_top] at hmem
    exact hmem⟩, rfl⟩

/-- The point `(O², t e_1^*, t² det)`, `D_1 = [0]`, of `^{(1)}Q'_{2,ex}` over `𝔸¹_ℚ` is not in
`^{(1)}Q^0_{2,ex}'`.
Catalogue: rt-def-y-avoiding-open-substacks-dp-k-y-dq-y-k-1-ex. -/
theorem not_pluckerStratumPrimeExAt_flagPointPlucker :
    ¬ ∃ z : PluckerStratumPrimeExAt a1Proj T0 omegaA1 origin 2 ![1], z.obj = flagPointPlucker := by
  rintro ⟨⟨x, hx⟩, h⟩
  change x = _ at h
  subst h
  exact not_isNonvanishingAt_of_cutOut (flagKappaPow_one_cutOut one_pos (by norm_num))
    (hx 1 one_pos le_rfl)

/-- `^{()}Q^y_{1,ex}' = ^{()}Q'_{1,ex}`: for `k = 0` there is no condition on `κ_1`.
Catalogue: rt-def-y-avoiding-open-substacks-dp-k-y-dq-y-k-1-ex. -/
theorem pluckerStratumPrimeExAt_elim0 (x : PluckerStratumPrimeEx p T ω n (Fin.elim0 : Fin 0 → ℕ)) :
    ∃ z : PluckerStratumPrimeExAt p T ω y n (Fin.elim0 : Fin 0 → ℕ), z.obj = x :=
  ⟨⟨x, fun _ _ hk ↦ absurd hk (by omega)⟩, rfl⟩

/-- `Q^∅_k = Q_k`: with no points there is no condition.
Catalogue: rt-def-multi-point-open-substack-q-y-k-product-groupoid-hn-y-k-y-fi. -/
theorem interpolatingQAtPoints_empty {k : ℕ} (q : InterpolatingQ p T ω n k) :
    ∃ z : InterpolatingQAtPoints p T ω (Fin.elim0 : Fin 0 → (Over.mk (𝟙 S) ⟶ Over.mk p))
      (fun j ↦ j.elim0) n k, z.obj = q :=
  ⟨⟨q, fun j ↦ j.elim0⟩, rfl⟩

/-- `Q^{y_1,y_2}_k = Q^{y_1}_k ∩ Q^{y_2}_k`.
Catalogue: rt-def-multi-point-open-substack-q-y-k-product-groupoid-hn-y-k-y-fi. -/
theorem interpolatingQAtPoints_two {k : ℕ} (y₁ y₂ : Over.mk (𝟙 S) ⟶ Over.mk p)
    (hy : Pairwise fun j l ↦ Disjoint (Set.range (![y₁, y₂] j).left)
      (Set.range (![y₁, y₂] l).left)) (q : InterpolatingQ p T ω n k) :
    (∃ z : InterpolatingQAtPoints p T ω ![y₁, y₂] hy n k, z.obj = q) ↔
      q.Avoids y₁ ∧ q.Avoids y₂ := by
  constructor
  · rintro ⟨⟨q', hq⟩, h⟩
    change q' = q at h
    subst h
    exact ⟨hq 0, hq 1⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨q, fun j ↦ ?_⟩, rfl⟩
    fin_cases j
    exacts [h₁, h₂]

/-- Over `𝔸¹_ℚ`, for any tuple of points one of which is `0`, the point `(O², κ_1^* = t e_1^*)` of
`Q_1` is not in `Q^y_1`: `κ_1` vanishes at `0`.
Catalogue: rt-def-multi-point-open-substack-q-y-k-product-groupoid-hn-y-k-y-fi. -/
theorem not_interpolatingQAtPoints_gl2 {m : ℕ} (y : Fin m → (Over.mk (𝟙 S0) ⟶ Over.mk a1Proj))
    (hy : Pairwise fun j l ↦ Disjoint (Set.range (y j).left) (Set.range (y l).left))
    (j : Fin m) (hj : y j = origin) :
    ¬ ∃ z : InterpolatingQAtPoints a1Proj T0 omegaA1 y hy 2 1,
      z.obj = PluckerData.forget.obj gl2Point := by
  rintro ⟨⟨q, hq⟩, h⟩
  change q = _ at h
  subst h
  have h' := hq j
  rw [hj] at h'
  exact not_interpolatingQAt_gl2 ⟨⟨_, h'⟩, rfl⟩

/-- The point `(O, κ_1 = 1)` of `Q_1` for `GL_1` over `𝔸¹_ℚ` lies in `Q^y_1` for every tuple `y`.
Catalogue: rt-def-multi-point-open-substack-q-y-k-product-groupoid-hn-y-k-y-fi. -/
theorem linePoint_interpolatingQAtPoints {m : ℕ}
    (y : Fin m → (Over.mk (𝟙 S0) ⟶ Over.mk a1Proj))
    (hy : Pairwise fun j l ↦ Disjoint (Set.range (y j).left) (Set.range (y l).left)) :
    ∃ z : InterpolatingQAtPoints a1Proj T0 omegaA1 y hy 1 1, z.obj = linePoint a1Proj T0
      (fun i ↦ family.const a1Proj T0 (omegaA1.line (-(pluckerDegree 1 i : ℤ)))) eConst :=
  ⟨⟨_, fun j ↦ by
    obtain ⟨⟨q, hq⟩, hz⟩ := linePoint_interpolatingQAt (y j)
    change q = _ at hz
    subst hz
    exact hq⟩, rfl⟩

/-- In `Q_{1,1}` for `n = 3`, `κ_1^* : M_1^* → Ω^{-2}` (`Ω^{n-1} → M_1`) is nonzero on fibres: the
twists are those of rank `n`, not `n_1`.
Catalogue: rt-def-stack-q-n1-k-partial-pl-cker-data-bun-n1. -/
theorem partialQ_degree (q : PartialQ p T ω 3 1 1) :
    ∃ κ : q.dual.AlternatingHom (family.const p T (ω.line (-2))) 1,
      κ.IsFibrewiseNonzero (pullback.snd p T.hom) := by
  rw [show (-2 : ℤ) = -(pluckerDegree 3 1 : ℤ) by
    simp only [Int.reduceNeg, pluckerDegree, Finset.range_one, Nat.add_one_sub_one,
      Finset.sum_singleton, tsub_zero, Nat.cast_ofNat]]
  exact ⟨q.kappa 1 one_pos le_rfl, q.nonzero 1 one_pos le_rfl⟩

/-- `Q_{1,1}` for `n = 2` over `𝔸¹_ℚ` contains `(M_1 = O, κ_1 = 1 : Ω^{n-1} = O → M_1)`: `M_1` has
rank `n_1 = 1`, not `n`.
Catalogue: rt-def-stack-q-n1-k-partial-pl-cker-data-bun-n1. -/
theorem partialQ_linePoint : Nonempty (PartialQ a1Proj T0 omegaA1 2 1 1) :=
  ⟨linePoint a1Proj T0 _ eConst⟩

/-- Over a nonempty `T` with `X_T = ∅`, `Q_{n_1,1}(T)` is empty: `κ_1` must be nonzero on fibres.
Catalogue: rt-def-stack-q-n1-k-partial-pl-cker-data-bun-n1. -/
theorem partialQ_isEmpty [Nonempty T.left] [IsEmpty (family p T)] (n₁ : ℕ) :
    IsEmpty (PartialQ p T ω n n₁ 1) :=
  ⟨fun q ↦ by
    obtain ⟨z, -⟩ := q.nonzero 1 one_pos le_rfl (Classical.arbitrary T.left)
    exact isEmptyElim z⟩

/-- At every point of `Fl^Q`, `M_2^* → M^*` is mono and `M^* → M_1^*` epi.
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
theorem flagQ_mono_epi {n₁ n₂ k : ℕ} (x : FlagQ p T ω n₁ n₂ k) : Mono x.ι ∧ Epi x.π :=
  ⟨x.exact.mono_f, x.exact.epi_g⟩

/-- `p_{n_1,n_2,k}` factors `κ_i` through `Λ^i M_1 ⊂ Λ^i M`: `κ_i^*` of the image vanishes as soon
as one argument comes from `M_2^*`.
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
theorem flagQ_toQ_kappa_eq_zero {n₁ n₂ k : ℕ} (x : FlagQ p T ω n₁ n₂ k) (i : ℕ) (hi : 0 < i)
    (hk : i ≤ k) (U : (family p T).Opens) (v : Fin i → Γ(x.dual, U)) (j : Fin i)
    (w : Γ(x.second.dual, U)) (hv : v j = x.ι.app U w) :
    ((FlagQ.toQ.obj x).kappa i hi hk).app U v = 0 := by
  show (x.first.kappa i hi hk).app U (fun l ↦ x.π.app U (v l)) = 0
  refine AlternatingMap.map_coord_zero _ j ?_
  have h := congrArg (fun g ↦ Scheme.Modules.Hom.app g U w) x.zero
  rw [hv]
  exact h

/-- Over a nonempty `T` with `X_T = ∅`, `Fl^Q_{n_1,n_2,k}(T)` is empty for `k ≥ 1`: `κ_1` must be
nonzero on fibres.
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
theorem flagQ_isEmpty [Nonempty T.left] [IsEmpty (family p T)] (n₁ n₂ : ℕ) {k : ℕ}
    (hk : 1 ≤ k) : IsEmpty (FlagQ p T ω n₁ n₂ k) :=
  ⟨fun x ↦ by
    obtain ⟨z, -⟩ := x.first.nonzero 1 one_pos hk (Classical.arbitrary T.left)
    exact isEmptyElim z⟩

/-- `q_{n_1,n_2,k}` is the base change of `q_{n_1,n_2} = q_{n_1,n_2,0}` on objects: a point of
`Fl^n_{n_1,n_2} = Fl^Q_{n_1,n_2,0}` and a point of `Q_{n_1,k}` on the same `M_1^*` lift to a point
of `Fl^Q_{n_1,n_2,k}` over both, with the same `M^*`.
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
theorem flagQ_toProd_lift {n₁ n₂ k : ℕ} (z : FlagQ p T ω n₁ n₂ 0)
    (a : PartialQ p T ω (n₁ + n₂) n₁ k) (h : a.dual = z.first.dual) :
    ∃ x : FlagQ p T ω n₁ n₂ k, FlagQ.toProd.obj x = (a, z.second) ∧ x.dual = z.dual := by
  obtain ⟨E, hE, κ, hκ, hpl⟩ := a
  subst h
  exact ⟨⟨⟨_, hE, κ, hκ, hpl⟩, z.second, z.dual, z.dual_rank, z.ι, z.π, z.zero, z.exact,
    z.surj⟩, rfl, rfl⟩

/-- `O` as a point of `Bun_1 = Q_0`: rank `1`, no `κ`. -/
def bunOnePoint : InterpolatingQ a1Proj T0 omegaA1 1 0 where
  dual := unitM _
  dual_rank := unitM_rank _
  kappa i _ _ := zeroKappa _ _ i
  nonzero _ _ hk := absurd hk (by omega)
  plucker _ _ := isPlucker_zero 0

/-- `0 → O → O² → O → 0`, `e_2` then `e_1^*`, is split: retraction `e_2^*`, section `e_1`. -/
def flagQSplitting (Y : Scheme.{u}) :
    (ShortComplex.mk (basisVec Y 1) (coordProj Y 0) (basisVec_one_coordProj_zero Y)).Splitting where
  r := coordProj Y 1
  s := basisVec Y 0
  f_r := basisVec_one_coordProj_one Y
  s_g := basisVec_zero_coordProj_zero Y
  id := by rw [add_comm]; exact coordProj_basisVec_sum Y

/-- The point of `Fl^Q_{1,1,1}` over `𝔸¹_ℚ` (`n = 2`, `T = S = Spec ℚ`): the split extension
`0 → M_2^* = O →(e_2) M^* = O² →(e_1^*) M_1^* = O → 0`, with `(M_1^*, κ_1^* = 1)` the point
`(O, 1)` of `Q_{1,1}` and `M_2^* = O ∈ Bun_1`; `e_1^*` is onto on sections.
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
def flagQPoint : FlagQ a1Proj T0 omegaA1 1 1 1 where
  first := linePoint a1Proj T0 _ eConst
  second := bunOnePoint
  dual := freeTwo _
  dual_rank := freeTwo_rank _
  ι := basisVec _ 1
  π := coordProj _ 0
  zero := basisVec_one_coordProj_zero _
  exact := (flagQSplitting _).shortExact
  surj V _ a := ⟨pairSection V a 0, coordProj_zero_pairSection V a 0⟩

/-- The unipotent automorphism `v ↦ v + e_1^*(v) e_2` of the extension `flagQPoint`: identity on
`(M_1^*, κ)` and on `M_2^*`, the shear by `M_1^* → M_2^*` on `M^* = O²`.
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
def flagQShear : FlagQ.Hom flagQPoint flagQPoint where
  first := 𝟙 _
  second := 𝟙 _
  iso := unipotentIso _
  ι := by
    show basisVec _ 1 ≫ (𝟙 _ + coordProj _ 0 ≫ basisVec _ 1) = 𝟙 _ ≫ basisVec _ 1
    rw [Preadditive.comp_add, ← Category.assoc, basisVec_one_coordProj_zero, zero_comp,
      add_zero, Category.comp_id, Category.id_comp]
  π := by
    show coordProj _ 0 ≫ 𝟙 _ = (𝟙 _ + coordProj _ 0 ≫ basisVec _ 1) ≫ coordProj _ 0
    rw [Preadditive.add_comp, Category.assoc, basisVec_one_coordProj_zero, comp_zero, add_zero,
      Category.comp_id, Category.id_comp]

/-- The shear is not the identity of `flagQPoint`: `Fl^Q_{1,1,1}` has a non-trivial automorphism
group `Hom(M_1^*, M_2^*)` at a split point.
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
theorem flagQShear_ne_id : flagQShear ≠ 𝟙 flagQPoint := fun h ↦ by
  have h' := congrArg (fun f : FlagQ.Hom flagQPoint flagQPoint ↦ f.iso.hom ≫ coordProj _ 1) h
  change (𝟙 _ + coordProj _ 0 ≫ basisVec _ 1) ≫ coordProj _ 1 = 𝟙 _ ≫ coordProj _ 1 at h'
  rw [Preadditive.add_comp, Category.assoc, basisVec_one_coordProj_one, Category.comp_id,
    Category.id_comp, add_eq_left] at h'
  have h0 := congrArg (basisVec _ 0 ≫ ·) h'
  simp only [basisVec_zero_coordProj_zero, comp_zero] at h0
  have : Nonempty (family a1Proj T0) := ⟨exists_mem_basicOpen_coordTT.choose⟩
  exact not_isZero_of_rank_one (unitM_rank _) ((IsZero.iff_id_eq_zero _).2 h0)

end QTowerLocalSanity
