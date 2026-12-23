import Canon.Topology.Knot.Khovanov.Lee

noncomputable section

open scoped TensorProduct

universe u

namespace Khovanov.Lee.EdgeDifference

variable {R : Type u} [CommRing R] {ι κ : Type*}

/-- In the tensor product over `κ` of copies of a commutative algebra `A`, the product over `i`
of `x i` placed on the factor `f i` is the pure tensor whose factor `k` is the product of the
`x i` over the fibre of `f` at `k` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem prod_singleAlgHom {A : Type*} [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (x : ι → A) :
    ∏ i, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i) (x i) =
      ⨂ₜ[R] k, ∏ i ∈ Finset.univ.filter (fun i => f i = k), x i := by
  simp only [PiTensorProduct.singleAlgHom_apply]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  funext k
  rw [Finset.prod_apply, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : f i = k
  · subst h
    simp
  · simp [h]

/-- Over any commutative `R`, Lee's merge along any `f : ι → κ` sends the pure tensor of `v` to
the pure tensor whose factor `k` is the product in `A′` of the `v i` over the fibre of `f` at `k`,
carried back to `V` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem mulAlong_tprod [Fintype ι] [DecidableEq κ] (f : ι → κ) (v : ι → DualNumber R) :
    mulAlong (R := R) f (⨂ₜ[R] i, v i) =
      ⨂ₜ[R] k, (equiv R).symm
        (∏ i ∈ Finset.univ.filter (fun i => f i = k), equiv R (v i)) := by
  simp only [mulAlong, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
    PiTensorProduct.congr_tprod, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply]
  rw [prod_singleAlgHom, PiTensorProduct.congr_symm_tprod]

/-- Over any commutative `R`, Khovanov's merge along any `f : ι → κ` sends the pure tensor of `v`
to the pure tensor whose factor `k` is the product of the `v i` over the fibre of `f` at `k`
(module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem khovanov_mulAlong_tprod [Fintype ι] [DecidableEq κ] (f : ι → κ)
    (v : ι → DualNumber R) :
    Khovanov.mulAlong R f (⨂ₜ[R] i, v i) =
      ⨂ₜ[R] k, ∏ i ∈ Finset.univ.filter (fun i => f i = k), v i := by
  simp only [Khovanov.mulAlong, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply]
  exact prod_singleAlgHom f v

/-- Over any commutative `R`, the product in `A′` of two elements of `V`, carried back to `V`, is
`m′`: `(V ≅ A′)⁻¹ (u · w) = m′(u ⊗ w)` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem equiv_symm_mul (u w : DualNumber R) :
    (equiv R).symm (equiv R u * equiv R w) = mul R (u ⊗ₜ w) := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  rw [LinearEquiv.symm_apply_eq]
  ext <;> simp [ea, mul, mulPhi, LinearMap.mul'_apply, TrivSqZeroExt.algebraMap_eq_inl]

/-- Over any commutative `R`, on a set `s` of at most one circle the product in `A′`, carried back
to `V`, is the product in `V` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem equiv_symm_prod_of_card_le_one (s : Finset ι) (v : ι → DualNumber R)
    (hs : s.card ≤ 1) :
    (equiv R).symm (∏ i ∈ s, equiv R (v i)) = ∏ i ∈ s, v i := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · subst h
    rw [Finset.prod_empty, Finset.prod_empty, LinearEquiv.symm_apply_eq]
    ext <;> simp [ea, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · obtain rfl : s = {a} := Finset.eq_singleton_iff_unique_mem.2
      ⟨ha, fun b hb => Finset.card_le_one.1 hs b hb a ha⟩
    simp

/-- Over any commutative `R`, for a merge along any `f : ι → κ` with one fibre of two circles
`{i₁, i₂}` (the fibre over `f i₁`) and every other fibre of at most one circle, Lee's map minus
Khovanov's is `m^Φ` on the merging pair tensored with the identity on the other circles: the pure
tensor of `v` goes to the pure tensor that has `m^Φ(v i₁ ⊗ v i₂)` on the circle `f i₁` and, on
every other circle `k`, the factor of `Khovanov.mulAlong R f`, which is `v i` for the one `i` over
`k` (and `1` if there is none) (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem mulAlong_sub_tprod [Fintype ι] [DecidableEq κ] (f : ι → κ) (i₁ i₂ : ι) (h12 : i₁ ≠ i₂)
    (hfib : ∀ i, f i = f i₁ ↔ i = i₁ ∨ i = i₂)
    (hrest : ∀ i j, f i = f j → f i ≠ f i₁ → i = j) (v : ι → DualNumber R) :
    (mulAlong (R := R) f - Khovanov.mulAlong R f) (⨂ₜ[R] i, v i) =
      ⨂ₜ[R] k, Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => f i = k), v i)
        (f i₁) (mulPhi R (v i₁ ⊗ₜ v i₂)) k := by
  classical
  have hpair : Finset.univ.filter (fun i => f i = f i₁) = {i₁, i₂} := by
    ext i
    simp [hfib]
  have hsub : ∀ k, k ≠ f i₁ → (Finset.univ.filter (fun i => f i = k)).card ≤ 1 := by
    intro k hk
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hrest a b (ha.trans hb.symm) (by rwa [ha])
  have hL : (fun k => (equiv R).symm
      (∏ i ∈ Finset.univ.filter (fun i => f i = k), equiv R (v i))) =
      Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => f i = k), v i)
        (f i₁) (mul R (v i₁ ⊗ₜ v i₂)) := by
    funext k
    by_cases hk : k = f i₁
    · subst hk
      rw [Function.update_self, hpair, Finset.prod_pair h12, equiv_symm_mul]
    · rw [Function.update_of_ne hk]
      exact equiv_symm_prod_of_card_le_one _ v (hsub k hk)
  have hK : Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => f i = k), v i)
      (f i₁) (v i₁ * v i₂) = fun k => ∏ i ∈ Finset.univ.filter (fun i => f i = k), v i := by
    funext k
    by_cases hk : k = f i₁
    · subst hk
      rw [Function.update_self, hpair, Finset.prod_pair h12]
    · rw [Function.update_of_ne hk]
  have hΦ : mulPhi R (v i₁ ⊗ₜ v i₂) = mul R (v i₁ ⊗ₜ v i₂) - v i₁ * v i₂ := by
    simp [mul, LinearMap.mul'_apply]
  rw [LinearMap.sub_apply, mulAlong_tprod, khovanov_mulAlong_tprod, hL, hΦ,
    MultilinearMap.map_update_sub, hK]

/-- For `f : κ → ι` with a section `σ` (`f ∘ σ = id`) and `k₂` the one index with
`σ (f k₂) ≠ k₂`, the product of `x i` over the fibre of `σ` at `k` is `1` at `k₂` and `x (f k)`
elsewhere (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem prod_fibre_section {M : Type*} [CommMonoid M] [Fintype ι] [DecidableEq κ] (f : κ → ι)
    (σ : ι → κ) (hσ : Function.LeftInverse f σ) (k₂ : κ) (hk₂ : ∀ k, σ (f k) ≠ k ↔ k = k₂)
    (x : ι → M) (k : κ) :
    ∏ i ∈ Finset.univ.filter (fun i => σ i = k), x i = if k = k₂ then 1 else x (f k) := by
  split_ifs with hk
  · subst hk
    refine Finset.prod_eq_one fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ((hk₂ _).2 rfl (by rw [← hi, hσ i])).elim
  · have hk' : σ (f k) = k := not_not.1 fun h => hk ((hk₂ k).1 h)
    rw [show Finset.univ.filter (fun i => σ i = k) = {f k} by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by rw [← h, hσ i], fun h => by rw [h, hk']⟩, Finset.prod_singleton]

/-- Over any commutative `R`, for a split along any `f : κ → ι` with a section `σ`
(`f ∘ σ = id`) and one circle `k₂` off the range of `σ` (the one `k` with `σ (f k) ≠ k`), Lee's
map minus Khovanov's is `Δ^Φ` on the split circle `f k₂` tensored with the identity on the other
circles: for the linear map `P` that puts `u ⊗ w` on the circles `(σ (f k₂), k₂)` and `v (f k)` on
every other circle `k`, the pure tensor of `v` goes to `P(Δ^Φ(v (f k₂)))` (module
`Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem comulAlong_sub_tprod [Fintype ι] [Fintype κ] [DecidableEq κ] (f : κ → ι) (σ : ι → κ)
    (hσ : Function.LeftInverse f σ) (k₂ : κ) (hk₂ : ∀ k, σ (f k) ≠ k ↔ k = k₂)
    (v : ι → DualNumber R)
    (P : DualNumber R ⊗[R] DualNumber R →ₗ[R] ⨂[R] _ : κ, DualNumber R)
    (hP : ∀ u w, P (u ⊗ₜ w) = ⨂ₜ[R] k,
      Function.update (Function.update (fun k => v (f k)) (σ (f k₂)) u) k₂ w k) :
    (comulAlong (R := R) f σ - Khovanov.comulAlong R f σ) (⨂ₜ[R] i, v i) =
      P (comulPhi R (v (f k₂))) := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  have es : ∀ z : LeeAlgebra R,
      (equiv R).symm z = TrivSqZeroExt.inl z.re + TrivSqZeroExt.inr z.im := fun _ => rfl
  have hne : σ (f k₂) ≠ k₂ := (hk₂ k₂).2 rfl
  have hf1 : f (σ (f k₂)) = f k₂ := hσ (f k₂)
  have hfilt : Finset.univ.filter (fun k => σ (f k) ≠ k) = {k₂} := by
    ext k
    simp [hk₂]
  have s1 : (equiv R).symm 1 = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    ext <;> simp [ea, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have sω : (equiv R).symm QuadraticAlgebra.omega = DualNumber.eps := by
    rw [LinearEquiv.symm_apply_eq]
    ext <;> simp [ea]
  have c1 : Khovanov.comul R 1 = 1 ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ 1 := by
    simp [Khovanov.comul]
  have hLee : comulAlong f σ (⨂ₜ[R] i, v i) = P (v (f k₂) ⊗ₜ DualNumber.eps +
      (equiv R).symm (QuadraticAlgebra.omega * equiv R (v (f k₂))) ⊗ₜ 1) := by
    rw [map_add, hP, hP]
    simp only [comulAlong, LinearMap.comp_apply, mulAlong_tprod, LinearEquiv.arrowCongr_apply,
      LinearEquiv.symm_symm, PiTensorProduct.congr_tprod, LinearEquiv.apply_symm_apply,
      prod_fibre_section f σ hσ k₂ hk₂, hfilt, Finset.sum_singleton, map_add,
      TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.mul_tprod_tprod, LinearMap.add_apply,
      PiTensorProduct.congr_symm_tprod]
    congr 1 <;> congr 1 <;> funext k <;> rcases eq_or_ne k k₂ with rfl | h2
    · simp [sω]
    · rcases eq_or_ne k (σ (f k₂)) with rfl | h1
      · simp [h2, hf1]
      · simp [h1, h2]
    · simp [hne, s1]
    · rcases eq_or_ne k (σ (f k₂)) with rfl | h1
      · simp [h2, hf1]
      · simp [h1, h2]
  have hKh : Khovanov.comulAlong R f σ (⨂ₜ[R] i, v i) = P (v (f k₂) ⊗ₜ DualNumber.eps +
      (DualNumber.eps * v (f k₂)) ⊗ₜ 1) := by
    rw [map_add, hP, hP]
    simp only [Khovanov.comulAlong, LinearMap.comp_apply, khovanov_mulAlong_tprod,
      prod_fibre_section f σ hσ k₂ hk₂, hfilt, Finset.sum_singleton, c1, map_add,
      TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.mul_tprod_tprod, LinearMap.add_apply]
    congr 1 <;> congr 1 <;> funext k <;> rcases eq_or_ne k k₂ with rfl | h2
    · simp
    · rcases eq_or_ne k (σ (f k₂)) with rfl | h1
      · simp [h2, hf1]
      · simp [h1, h2]
    · simp [hne]
    · rcases eq_or_ne k (σ (f k₂)) with rfl | h1
      · simp [h2, hf1]
      · simp [h1, h2]
  have hd : (equiv R).symm (QuadraticAlgebra.omega * equiv R (v (f k₂))) -
      DualNumber.eps * v (f k₂) = (v (f k₂)).snd • (1 : DualNumber R) := by
    ext <;> simp [ea, es]
  rw [LinearMap.sub_apply, hLee, hKh, ← map_sub, add_sub_add_left_eq_sub,
    ← TensorProduct.sub_tmul, hd]
  simp [comulPhi, TensorProduct.smul_tmul']

section Cube

variable {X : Type u} [Fintype X] [DecidableEq X] {res : (X → Bool) → Set (ℝ × ℝ)}
  [∀ J, Fintype (ConnectedComponents (res J))] {edge : ∀ J x, J x = false →
    CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
  {C : CubeComplex R res edge}

open Classical in
/-- Over any commutative `R`, on a merge edge of a Lee cube along `f` with one fibre of two
circles `{i₁, i₂}` and every other fibre of at most one circle, `L.edge' - edge` is `m^Φ` on the
two merging factors tensored with the identity on the rest: the pure tensor of `v` goes to the
pure tensor with `m^Φ(v i₁ ⊗ v i₂)` on the circle `f i₁` and the factor of `Khovanov.mulAlong R f`
on every other circle (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem edge_sub_merge (L : LeeCube C) (J : X → Bool) (x : X) (h : J x = false)
    (f : ConnectedComponents (res J) → ConnectedComponents (res (Function.update J x true)))
    (hm : edge J x h = Khovanov.mulAlong R f ∧ L.edge' J x h = mulAlong f)
    (i₁ i₂ : ConnectedComponents (res J)) (h12 : i₁ ≠ i₂)
    (hfib : ∀ i, f i = f i₁ ↔ i = i₁ ∨ i = i₂)
    (hrest : ∀ i j, f i = f j → f i ≠ f i₁ → i = j)
    (v : ConnectedComponents (res J) → DualNumber R) :
    (L.edge' J x h - edge J x h) (⨂ₜ[R] i, v i) =
      ⨂ₜ[R] k, Function.update (fun k => ∏ i ∈ Finset.univ.filter (fun i => f i = k), v i)
        (f i₁) (mulPhi R (v i₁ ⊗ₜ v i₂)) k := by
  rw [hm.1, hm.2]
  exact mulAlong_sub_tprod f i₁ i₂ h12 hfib hrest v

open Classical in
/-- Over any commutative `R`, on a split edge of a Lee cube along `(f, σ)` with `f ∘ σ = id` and
one circle `k₂` off the range of `σ`, `L.edge' - edge` is `Δ^Φ` on the splitting factor `f k₂`
tensored with the identity: for the linear map `P` that puts `u ⊗ w` on the circles
`(σ (f k₂), k₂)` and `v (f k)` on every other circle `k`, the pure tensor of `v` goes to
`P(Δ^Φ(v (f k₂)))` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem edge_sub_split (L : LeeCube C) (J : X → Bool) (x : X) (h : J x = false)
    (f : ConnectedComponents (res (Function.update J x true)) → ConnectedComponents (res J))
    (σ : ConnectedComponents (res J) → ConnectedComponents (res (Function.update J x true)))
    (hs : edge J x h = Khovanov.comulAlong R f σ ∧ L.edge' J x h = comulAlong f σ)
    (hσ : Function.LeftInverse f σ) (k₂ : ConnectedComponents (res (Function.update J x true)))
    (hk₂ : ∀ k, σ (f k) ≠ k ↔ k = k₂) (v : ConnectedComponents (res J) → DualNumber R)
    (P : DualNumber R ⊗[R] DualNumber R →ₗ[R] CubeModule R res (Function.update J x true))
    (hP : ∀ u w, P (u ⊗ₜ w) = ⨂ₜ[R] k,
      Function.update (Function.update (fun k => v (f k)) (σ (f k₂)) u) k₂ w k) :
    (L.edge' J x h - edge J x h) (⨂ₜ[R] i, v i) = P (comulPhi R (v (f k₂))) := by
  rw [hs.1, hs.2]
  exact comulAlong_sub_tprod f σ hσ k₂ hk₂ v P hP

end Cube

end Khovanov.Lee.EdgeDifference
