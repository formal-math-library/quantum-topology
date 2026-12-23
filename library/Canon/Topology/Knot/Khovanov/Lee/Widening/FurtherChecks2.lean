import Canon.Topology.Knot.Khovanov.Lee

noncomputable section

universe u

namespace Khovanov.Lee.EdgePhi

open scoped TensorProduct

variable {R : Type u} [CommRing R] {ι κ : Type*}

variable (R) in
/-- The map `V → V`, `r + s x ↦ s`: the `x`-coefficient, as a multiple of `1`. Both `m^Φ` and
`Δ^Φ` factor through it: `m^Φ(u ⊗ w) = π(u) π(w)`, `Δ^Φ(u) = π(u) ⊗ 1`.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
def epsPart : DualNumber R →ₗ[R] DualNumber R :=
  Algebra.linearMap R (DualNumber R) ∘ₗ TrivSqZeroExt.sndHom R R

/-- The along-`f` version of `m^Φ` for a merge of the circles `i₁`, `i₂`: apply `π` to the
factors `i₁` and `i₂`, then Khovanov's merge along `f`; on a pure tensor it is `m^Φ` on the pair
and the identity on the other circles (`mulPhiAlong_tprod`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
def mulPhiAlong [Fintype ι] [DecidableEq ι] [DecidableEq κ] (f : ι → κ) (i₁ i₂ : ι) :
    (⨂[R] _ : ι, DualNumber R) →ₗ[R] ⨂[R] _ : κ, DualNumber R :=
  Khovanov.mulAlong R f ∘ₗ PiTensorProduct.map
    (Function.update (Function.update (fun _ => LinearMap.id) i₁ (epsPart R)) i₂ (epsPart R))

/-- The along-`(f, σ)` version of `Δ^Φ` for a split: for each circle `k` off the image of `σ`,
apply `π` to the factor `f k`, then Khovanov's merge along `σ` (the circle `k` receives `1`); on a
pure tensor it is `Δ^Φ` on the split circle and the identity on the other circles
(`comulPhiAlong_tprod`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
def comulPhiAlong [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (f : κ → ι)
    (σ : ι → κ) : (⨂[R] _ : ι, DualNumber R) →ₗ[R] ⨂[R] _ : κ, DualNumber R :=
  ∑ k ∈ Finset.univ.filter fun k => σ (f k) ≠ k,
    Khovanov.mulAlong R σ ∘ₗ PiTensorProduct.map
      (Function.update (fun _ => LinearMap.id) (f k) (epsPart R))

/-- `m^Φ(u ⊗ w) = π(u) π(w)`.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem mulPhi_tmul (u w : DualNumber R) : mulPhi R (u ⊗ₜ w) = epsPart R u * epsPart R w := by
  ext <;> simp [mulPhi, epsPart, TrivSqZeroExt.algebraMap_eq_inl]

/-- `Δ^Φ(u) = π(u) ⊗ 1`.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem comulPhi_apply (u : DualNumber R) : comulPhi R u = epsPart R u ⊗ₜ 1 := by
  simp [comulPhi, epsPart, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']

/-- Over a commutative `R`-algebra `A`, the product of the factors placed along `f : ι → κ` of a
pure tensor `⨂ v` is the pure tensor of the products over the fibres of `f`.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem lift_single_tprod {A : Type*} [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (v : ι → A) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R ι (⨂[R] _ : κ, A)).compLinearMap
        fun i => (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i)).toLinearMap)
      (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R fun k => ∏ i ∈ Finset.univ.filter (fun i => f i = k), v i := by
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  simp only [AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  funext k
  rw [Finset.prod_apply, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [MonoidHom.mulSingle_apply, Pi.mulSingle_apply, eq_comm]

/-- `V ≅ A′` undoes itself on a product over at most one factor.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem equiv_symm_prod_subsingleton (s : Finset ι) (hs : ∀ i ∈ s, ∀ j ∈ s, i = j)
    (v : ι → DualNumber R) : (equiv R).symm (∏ i ∈ s, equiv R (v i)) = ∏ i ∈ s, v i := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [Finset.prod_empty, Finset.prod_empty, LinearEquiv.symm_apply_eq]
    ext <;> rfl
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => hs j hj i hi⟩,
      Finset.prod_singleton, Finset.prod_singleton, LinearEquiv.symm_apply_apply]

/-- For a merge `f` whose one fibre of more than one circle is `{i₁, i₂}`: the fibre of `f i₁` is
`{i₁, i₂}`.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem filter_eq_pair [Fintype ι] [DecidableEq ι] [DecidableEq κ] (f : ι → κ) {i₁ i₂ : ι}
    (hf : f i₁ = f i₂) (hfib : ∀ i j, i ≠ j → f i = f j → i = i₁ ∨ i = i₂) :
    Finset.univ.filter (fun i => f i = f i₁) = {i₁, i₂} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    by_cases hi : i = i₁
    · exact Or.inl hi
    · exact hfib i i₁ hi h
  · rintro (rfl | rfl)
    · rfl
    · exact hf.symm

/-- For a merge `f` whose one fibre of more than one circle is `{i₁, i₂}`: every other fibre has
at most one circle.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem filter_subsingleton [Fintype ι] [DecidableEq κ] (f : ι → κ) {i₁ i₂ : ι}
    (hf : f i₁ = f i₂) (hfib : ∀ i j, i ≠ j → f i = f j → i = i₁ ∨ i = i₂) (k : κ)
    (hk : k ≠ f i₁) : ∀ i ∈ Finset.univ.filter (fun i => f i = k),
      ∀ j ∈ Finset.univ.filter (fun i => f i = k), i = j := by
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  by_contra hij
  rcases hfib i j hij (hi.trans hj.symm) with rfl | rfl
  · exact hk hi.symm
  · exact hk (hi.symm.trans hf.symm)

/-- On a pure tensor, `mulPhiAlong f i₁ i₂` is `m^Φ` on the factors `i₁`, `i₂` at the circle
`f i₁` and, at every other circle `k`, the product over its fibre (the identity on a fibre of one
circle), when `{i₁, i₂}` is the one fibre of `f` of more than one circle.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem mulPhiAlong_tprod [Fintype ι] [DecidableEq ι] [DecidableEq κ] (f : ι → κ) {i₁ i₂ : ι}
    (h12 : i₁ ≠ i₂) (hf : f i₁ = f i₂) (hfib : ∀ i j, i ≠ j → f i = f j → i = i₁ ∨ i = i₂)
    (v : ι → DualNumber R) :
    mulPhiAlong f i₁ i₂ (⨂ₜ[R] i, v i) =
      ⨂ₜ[R] k, Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => f i = k), v i)
        (f i₁) (mulPhi R (v i₁ ⊗ₜ v i₂)) k := by
  simp only [mulPhiAlong, LinearMap.coe_comp, Function.comp_apply, PiTensorProduct.map_tprod]
  rw [Khovanov.mulAlong, lift_single_tprod]
  congr 1
  funext k
  by_cases hk : k = f i₁
  · subst hk
    rw [Function.update_self, filter_eq_pair f hf hfib, Finset.prod_pair h12,
      Function.update_of_ne h12, Function.update_self, Function.update_self, mulPhi_tmul]
  · rw [Function.update_of_ne hk]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 : i ≠ i₁ := by rintro rfl; exact hk hi.symm
    have h2 : i ≠ i₂ := by rintro rfl; exact hk (hi.symm.trans hf.symm)
    rw [Function.update_of_ne h2, Function.update_of_ne h1, LinearMap.id_apply]

/-- Along a merge `f : ι → κ` whose one fibre of more than one circle is `{i₁, i₂}`, Lee's merge
minus Khovanov's sends `⨂ v` to `m^Φ(v i₁ ⊗ v i₂)` at the circle `f i₁` and the product over the
fibre (the identity on a fibre of one circle) at every other circle (module
`Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem mulAlong_sub_tprod [Fintype ι] [DecidableEq ι] [DecidableEq κ] (f : ι → κ) {i₁ i₂ : ι}
    (h12 : i₁ ≠ i₂) (hf : f i₁ = f i₂) (hfib : ∀ i j, i ≠ j → f i = f j → i = i₁ ∨ i = i₂)
    (v : ι → DualNumber R) :
    (mulAlong (R := R) f - Khovanov.mulAlong R f) (⨂ₜ[R] i, v i) =
      ⨂ₜ[R] k, Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => f i = k), v i)
        (f i₁) (mulPhi R (v i₁ ⊗ₜ v i₂)) k := by
  set g : κ → DualNumber R := fun k => ∏ i ∈ Finset.univ.filter (fun i => f i = k), v i with hg
  have hm : (equiv R).symm (equiv R (v i₁) * equiv R (v i₂)) =
      v i₁ * v i₂ + mulPhi R (v i₁ ⊗ₜ v i₂) := by
    rw [LinearEquiv.symm_apply_eq]
    have ea : ∀ w : DualNumber R, equiv R w = ⟨w.fst, w.snd⟩ := fun _ => rfl
    ext <;> simp [ea, mulPhi, TrivSqZeroExt.algebraMap_eq_inl]
  have hL : mulAlong (R := R) f (⨂ₜ[R] i, v i) =
      ⨂ₜ[R] k, Function.update g (f i₁) (g (f i₁) + mulPhi R (v i₁ ⊗ₜ v i₂)) k := by
    simp only [mulAlong, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
      PiTensorProduct.congr_tprod, lift_single_tprod, PiTensorProduct.congr_symm_tprod]
    congr 1
    funext k
    by_cases hk : k = f i₁
    · subst hk
      rw [Function.update_self, hg]
      simp only [filter_eq_pair f hf hfib, Finset.prod_pair h12]
      exact hm
    · rw [Function.update_of_ne hk]
      exact equiv_symm_prod_subsingleton _ (filter_subsingleton f hf hfib k hk) v
  have hK : Khovanov.mulAlong R f (⨂ₜ[R] i, v i) = ⨂ₜ[R] k, g k := by
    rw [Khovanov.mulAlong, lift_single_tprod]
  rw [LinearMap.sub_apply, hL, hK, MultilinearMap.map_update_add, Function.update_eq_self,
    add_sub_cancel_left]

/-- Along a merge `f : ι → κ` whose one fibre of more than one circle is `{i₁, i₂}`, Lee's merge
minus Khovanov's is `m^Φ` along `f` on the pair: `Lee.mulAlong f - Khovanov.mulAlong R f =
mulPhiAlong f i₁ i₂` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem mulAlong_sub_eq [Fintype ι] [DecidableEq ι] [DecidableEq κ] (f : ι → κ) {i₁ i₂ : ι}
    (h12 : i₁ ≠ i₂) (hf : f i₁ = f i₂) (hfib : ∀ i j, i ≠ j → f i = f j → i = i₁ ∨ i = i₂) :
    mulAlong (R := R) f - Khovanov.mulAlong R f = mulPhiAlong f i₁ i₂ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply]
  rw [mulAlong_sub_tprod f h12 hf hfib, mulPhiAlong_tprod f h12 hf hfib]

/-- Over a commutative `R`-algebra `A`, for circles `k₁ ≠ k₂`, multiplying the pure tensor `⨂ g` by
`x` placed at `k₁` times `y` placed at `k₂` multiplies the factors `k₁`, `k₂` by `x`, `y`.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem mul_lift_tmul_tprod {A : Type*} [CommRing A] [Algebra R A] [DecidableEq κ] {k₁ k₂ : κ}
    (h : k₁ ≠ k₂) (x y : A) (g : κ → A) :
    PiTensorProduct.mul (TensorProduct.lift (PiTensorProduct.mul.compl₁₂
        (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) k₁).toLinearMap
        (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) k₂).toLinearMap) (x ⊗ₜ y))
      (PiTensorProduct.tprod R g) =
      PiTensorProduct.tprod R
        (Function.update (Function.update g k₁ (x * g k₁)) k₂ (y * g k₂)) := by
  rw [TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.mul_tprod_tprod]
  congr 1
  funext k
  simp only [Pi.mul_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_apply, Function.update_apply]
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) h
  · subst h1; simp
  · subst h2; simp
  · simp

/-- For a section `σ` of `f` with one circle `k₂` off its image: the circles off the image of `σ`
are `{k₂}`.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem filter_ne_eq [Fintype κ] [DecidableEq κ] (f : κ → ι) (σ : ι → κ) {k₂ : κ}
    (hk₂ : ∀ k, σ (f k) ≠ k ↔ k = k₂) :
    Finset.univ.filter (fun k => σ (f k) ≠ k) = {k₂} := by
  ext k
  simp [hk₂]

/-- On a pure tensor, `comulPhiAlong f σ` is `Δ^Φ = π ⊗ 1` on the split circle: `π(v (f k₂))` at
the circle `σ (f k₂)`, the empty product `1` at `k₂`, and `v i` at `σ i` for the other circles,
when `σ` is a section of `f` with one circle `k₂` off its image.
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem comulPhiAlong_tprod [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (f : κ → ι)
    (σ : ι → κ) (hσ : Function.LeftInverse f σ) {k₂ : κ} (hk₂ : ∀ k, σ (f k) ≠ k ↔ k = k₂)
    (v : ι → DualNumber R) :
    comulPhiAlong f σ (⨂ₜ[R] i, v i) =
      ⨂ₜ[R] k, Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => σ i = k), v i)
        (σ (f k₂)) (epsPart R (v (f k₂))) k := by
  have h1 : Finset.univ.filter (fun i => σ i = σ (f k₂)) = {f k₂} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hσ.injective h, fun h => h ▸ rfl⟩
  simp only [comulPhiAlong, filter_ne_eq f σ hk₂, Finset.sum_singleton, LinearMap.coe_comp,
    Function.comp_apply, PiTensorProduct.map_tprod]
  rw [Khovanov.mulAlong, lift_single_tprod]
  congr 1
  funext k
  by_cases hk : k = σ (f k₂)
  · subst hk
    rw [Function.update_self, h1, Finset.prod_singleton, Function.update_self]
  · rw [Function.update_of_ne hk]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h0 : i ≠ f k₂ := by rintro rfl; exact hk hi.symm
    rw [Function.update_of_ne h0, LinearMap.id_apply]

/-- Along a split `(f, σ)` (`σ` a section of `f`) with one circle `k₂` off the image of `σ`,
Lee's split minus Khovanov's sends `⨂ v` to `Δ^Φ(v (f k₂)) = π(v (f k₂)) ⊗ 1` on the circles
`σ (f k₂)`, `k₂` and `v i` at `σ i` for the other circles (module
`Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem comulAlong_sub_tprod [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : κ → ι) (σ : ι → κ) (hσ : Function.LeftInverse f σ) {k₂ : κ}
    (hk₂ : ∀ k, σ (f k) ≠ k ↔ k = k₂) (v : ι → DualNumber R) :
    (comulAlong (R := R) f σ - Khovanov.comulAlong R f σ) (⨂ₜ[R] i, v i) =
      ⨂ₜ[R] k, Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => σ i = k), v i)
        (σ (f k₂)) (epsPart R (v (f k₂))) k := by
  have hne : σ (f k₂) ≠ k₂ := (hk₂ k₂).2 rfl
  have h1 : Finset.univ.filter (fun i => σ i = σ (f k₂)) = {f k₂} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hσ.injective h, fun h => h ▸ rfl⟩
  have h2 : Finset.univ.filter (fun i => σ i = k₂) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h
    exact hne (by rw [← h, hσ i])
  have hs : ∀ k, ∀ i ∈ Finset.univ.filter (fun i => σ i = k),
      ∀ j ∈ Finset.univ.filter (fun i => σ i = k), i = j := by
    intro k i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hσ.injective (hi.trans hj.symm)
  have ea : ∀ w : DualNumber R, equiv R w = ⟨w.fst, w.snd⟩ := fun _ => rfl
  have eω : (equiv R).symm QuadraticAlgebra.omega = DualNumber.eps := by
    rw [LinearEquiv.symm_apply_eq]
    ext <;> simp [ea]
  have eω' : ∀ w : DualNumber R, (equiv R).symm (QuadraticAlgebra.omega * equiv R w) =
      DualNumber.eps * w + epsPart R w := by
    intro w
    rw [LinearEquiv.symm_apply_eq]
    ext <;> simp [ea, epsPart, TrivSqZeroExt.algebraMap_eq_inl]
  have c1 : Khovanov.comul R 1 = 1 ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ 1 := by
    simp [Khovanov.comul]
  have e1 : (equiv R).symm 1 = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    ext <;> simp [ea, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hK : Khovanov.comulAlong R f σ (⨂ₜ[R] i, v i) =
      (⨂ₜ[R] k, Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => σ i = k), v i)
        k₂ DualNumber.eps k) +
        ⨂ₜ[R] k, Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => σ i = k), v i)
          (σ (f k₂)) (DualNumber.eps * v (f k₂)) k := by
    simp only [Khovanov.comulAlong, filter_ne_eq f σ hk₂, Finset.sum_singleton,
      LinearMap.coe_comp, Function.comp_apply, c1, map_add, LinearMap.add_apply]
    rw [Khovanov.mulAlong, lift_single_tprod, mul_lift_tmul_tprod hne,
      mul_lift_tmul_tprod hne]
    congr 1 <;> congr 1 <;> funext k
    all_goals
      by_cases ha : k = k₂
      · rw [ha]
        simp [hne.symm, h2]
      · by_cases hb : k = σ (f k₂)
        · rw [hb]
          simp [hne, h1]
        · simp only [Function.update_apply, ha, hb, if_false]
  have hL : comulAlong (R := R) f σ (⨂ₜ[R] i, v i) =
      (⨂ₜ[R] k, Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => σ i = k), v i)
        k₂ DualNumber.eps k) +
        ⨂ₜ[R] k, Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => σ i = k), v i)
          (σ (f k₂)) (DualNumber.eps * v (f k₂) + epsPart R (v (f k₂))) k := by
    simp only [comulAlong, mulAlong, filter_ne_eq f σ hk₂, Finset.sum_singleton,
      LinearMap.coe_comp, Function.comp_apply, LinearEquiv.arrowCongr_apply,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, PiTensorProduct.congr_tprod,
      lift_single_tprod, map_add, LinearMap.add_apply]
    rw [mul_lift_tmul_tprod hne, mul_lift_tmul_tprod hne,
      PiTensorProduct.congr_symm_tprod, PiTensorProduct.congr_symm_tprod]
    congr 1 <;> congr 1 <;> funext k
    all_goals
      by_cases ha : k = k₂
      · rw [ha]
        simp [hne.symm, h2, eω, e1]
      · by_cases hb : k = σ (f k₂)
        · rw [hb]
          simp [hne, h1, eω']
        · simp only [Function.update_apply, ha, hb, if_false]
          exact equiv_symm_prod_subsingleton _ (hs k) v
  rw [LinearMap.sub_apply, hL, hK, MultilinearMap.map_update_add]
  abel

/-- Along a split `(f, σ)` (`σ` a section of `f`) with one circle `k₂` off the image of `σ`,
Lee's split minus Khovanov's is `Δ^Φ` along `(f, σ)`: `Lee.comulAlong f σ -
Khovanov.comulAlong R f σ = comulPhiAlong f σ` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem comulAlong_sub_eq [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : κ → ι) (σ : ι → κ) (hσ : Function.LeftInverse f σ) {k₂ : κ}
    (hk₂ : ∀ k, σ (f k) ≠ k ↔ k = k₂) :
    comulAlong (R := R) f σ - Khovanov.comulAlong R f σ = comulPhiAlong f σ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply]
  rw [comulAlong_sub_tprod f σ hσ hk₂, comulPhiAlong_tprod f σ hσ hk₂]

section Cube

variable {X : Type u} [Fintype X] [DecidableEq X] {res : (X → Bool) → Set (ℝ × ℝ)}
  [∀ J, Fintype (ConnectedComponents (res J))] {edge : ∀ J x, J x = false →
    CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
  {C : CubeComplex R res edge}

open Classical in
/-- On a merge edge of a Lee cube along `f` whose one fibre of more than one circle is
`{i₁, i₂}`, `S′_e - S_e` (the edge map of `L.phi`) is `m^Φ` along `f` on the pair, the identity on
the other circles (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem LeeCube.edge_sub_of_merge (L : LeeCube C) {J : X → Bool} {x : X} (h : J x = false)
    (f : ConnectedComponents (res J) → ConnectedComponents (res (Function.update J x true)))
    (hE : edge J x h = Khovanov.mulAlong R f) (hE' : L.edge' J x h = mulAlong f)
    {i₁ i₂ : ConnectedComponents (res J)} (h12 : i₁ ≠ i₂) (hf : f i₁ = f i₂)
    (hfib : ∀ i j, i ≠ j → f i = f j → i = i₁ ∨ i = i₂) :
    L.edge' J x h - edge J x h = mulPhiAlong f i₁ i₂ := by
  rw [hE, hE']
  exact mulAlong_sub_eq f h12 hf hfib

open Classical in
/-- On a split edge of a Lee cube along `(f, σ)` (`σ` a section of `f`) with one circle `k₂` off
the image of `σ`, `S′_e - S_e` (the edge map of `L.phi`) is `Δ^Φ` along `(f, σ)` on the split
circle, the identity on the other circles (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem LeeCube.edge_sub_of_split (L : LeeCube C) {J : X → Bool} {x : X} (h : J x = false)
    (f : ConnectedComponents (res (Function.update J x true)) → ConnectedComponents (res J))
    (σ : ConnectedComponents (res J) → ConnectedComponents (res (Function.update J x true)))
    (hE : edge J x h = Khovanov.comulAlong R f σ) (hE' : L.edge' J x h = comulAlong f σ)
    (hσ : Function.LeftInverse f σ) {k₂ : ConnectedComponents (res (Function.update J x true))}
    (hk₂ : ∀ k, σ (f k) ≠ k ↔ k = k₂) :
    L.edge' J x h - edge J x h = comulPhiAlong f σ := by
  rw [hE, hE']
  exact comulAlong_sub_eq f σ hσ hk₂

end Cube

end Khovanov.Lee.EdgePhi
