/-
Tests of Kuperberg's value of a crossing code.
-/
import Canon.Published3.Kuperberg.KuperbergValue
import Canon.Published3.Kuperberg.CrossingCode.Sanity
import Canon.Published3.Kuperberg.HeegaardMove
import Canon.Lemmas.Links3.Kuperberg.RegularTrace
import Canon.Lemmas.Kuperberg.StabilisationMove
import Canon.Lemmas.Kuperberg.TwoCrossings

/-!
# Tests of Kuperberg's value

* The two traces are integrals, and for minimal diagrams the value is that of the library's
  `Kuperberg.IsValue`, which is computed with normalised integrals.
* For the group algebra of a finite group the value counts homomorphisms.
-/

namespace Published3.CrossingCode.ValueSanity

open Kuperberg

/-- The product of the 2-sphere and the circle: a circle in each family and no crossing. -/
def sphereCircle : CrossingCode 1 1 (Fin 0) where
  lower := ![[]]
  upper := ![[]]
  sign _ := 1

section Traces

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The dual trace at a linear form is the trace of its left multiplication. -/
theorem apply_dualLeftTrace (φ : H →ₗ[k] k) :
    φ (dualLeftTrace k H) = LinearMap.trace k (WithConv (H →ₗ[k] k))
      (LinearMap.mulLeft k (WithConv.toConv φ)) :=
  Module.apply_evalEquiv_symm_apply k H φ _

/-- **A circle without crossings contributes the dimension.** -/
theorem kuperbergContraction_sphereCircle :
    sphereCircle.kuperbergContraction k H = (Module.finrank k H : k) ^ 2 := by
  have h1 : leftTrace k H 1 = Module.finrank k H := by
    change LinearMap.trace k H (LinearMap.mul k H 1) = _
    rw [← LinearMap.trace_one]
    congr 1
    ext x
    simp
  have h2 : (1 : WithConv (H →ₗ[k] k)) (dualLeftTrace k H) = Module.finrank k H := by
    have : Module.Finite k (WithConv (H →ₗ[k] k)) :=
      Module.Finite.equiv (WithConv.linearEquiv k (H →ₗ[k] k)).symm
    refine (apply_dualLeftTrace (1 : WithConv (H →ₗ[k] k)).ofConv).trans ?_
    rw [WithConv.toConv_ofConv, LinearMap.mulLeft_one, LinearMap.trace_id,
      (WithConv.linearEquiv k (H →ₗ[k] k)).finrank_eq]
    exact congrArg _ Subspace.dual_finrank_eq
  simp [kuperbergContraction, IsValue.codeValue, contraction, circleWeight, sphereCircle, h1, h2, sq]

/-- **The traces are the integrals**, and their value on each other is the dimension. -/
theorem exists_integrals (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0) {Λ : H}
    {μ : H →ₗ[k] k} (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ)
    (h1 : μ Λ = 1) : ∃ c d : k, dualLeftTrace k H = c • Λ ∧ leftTrace k H = d • μ ∧
      c * d = Module.finrank k H := by
  rw [show leftTrace k H = _ from traceMul_eq hS, show dualLeftTrace k H = _ from dualTraceMul_eq hS]
  have hΛ0 : Λ ≠ 0 := fun h => by simp [h] at h1
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at h1
  obtain ⟨c, hc⟩ := Hopf.leftIntegral_eq_smul hΛ0 hΛ Hopf.mul_traceElement_of_field
  obtain ⟨d, hd'⟩ := Hopf.leftIntegralOn_eq_smul hμ0 hμ Hopf.rid_lTensor_traceFunctional_comul_of_field
  refine ⟨c, d, hc, hd', ?_⟩
  rw [← Hopf.traceFunctional_traceElement_of_involutive hS hd, hc, hd']
  simp [h1]

/-- **The value of a minimal diagram**, computed with normalised integrals. -/
theorem kuperbergValue_eq_codeValue {g : ℕ} {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0) {Λ : H} {μ : H →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1)
    (b : Module.Basis ι k H) (C : CrossingCode g g X) :
    C.kuperbergValue k H g =
      IsValue.codeValue b Λ μ (List.ofFn C.lower) (List.ofFn C.upper) C.sign := by
  classical
  obtain ⟨c, d, hc, hd', hcd⟩ := exists_integrals hS hd hΛ hμ h1
  have hl : ∀ x, (List.ofFn C.lower).flatten.count x = 1 := fun x => by
    refine List.count_eq_one_of_mem C.nodup_lower ?_
    obtain ⟨i, hi⟩ := C.exists_lower x
    exact List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩
  have hu : ∀ x, (List.ofFn C.upper).flatten.count x = 1 := fun x => by
    refine List.count_eq_one_of_mem C.nodup_upper ?_
    obtain ⟨i, hi⟩ := C.exists_upper x
    exact List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩
  rw [kuperbergValue, kuperbergContraction, hc, hd', codeValue_smul, List.length_ofFn,
    List.length_ofFn, ← mul_pow, hcd, codeValue_eq_of_basis (Module.finBasis k H) b Λ μ _ _ _ hl hu,
    ← mul_assoc, sub_self, zero_sub, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hd),
    one_mul]

/-- **The 3-sphere has the value one.** -/
theorem kuperbergValue_sphere (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0) :
    Sanity.sphere.kuperbergValue k H 1 = 1 := by
  obtain ⟨Λ, μ, hΛ, -, hμ, -, -, -, h1⟩ := Hopf.exists_integral_pair_of_involutive hS hd
  rw [kuperbergValue_eq_codeValue hS hd hΛ hμ h1 (Module.finBasis k H), ← h1]
  exact codeValue_singleton_one _ _ _

omit [FiniteDimensional k H] in
/-- The order of the circles of a family does not matter. -/
theorem contraction_cons {X ι : Type*} [Fintype ι] [Fintype X] [DecidableEq X]
    (b : Module.Basis ι k H) (l : List (H × List X)) (c : H × List X)
    (u : List ((H →ₗ[k] k) × List X)) (d : (H →ₗ[k] k) × List X) (f : X → H →ₗ[k] H) :
    contraction b (c :: l) (d :: u) f = contraction b (l ++ [c]) (u ++ [d]) f := by
  simp [contraction, circleWeight, mul_comm]

/-- The contraction of the two traces, with or without the antipode, is the dimension. -/
theorem leftTrace_dualLeftTrace (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0)
    (ε : ℤˣ) : leftTrace k H ((if ε = 1 then LinearMap.id else HopfAlgebra.antipode k)
      (dualLeftTrace k H)) = Module.finrank k H := by
  obtain ⟨Λ, μ, hΛ, -, hμ, -, -, -, h1⟩ := Hopf.exists_integral_pair_of_involutive hS hd
  obtain ⟨c, d, hc, hd', hcd⟩ := exists_integrals hS hd hΛ hμ h1
  have h2 : μ (HopfAlgebra.antipode k Λ) = 1 := by
    rw [← h1]
    exact DFunLike.congr_fun (Hopf.IsLeftIntegralOn.comp_antipode_eq_of_isInvolutory hS hd hΛ hμ h1) Λ
  rw [hc, hd', ← hcd]
  split_ifs
  · simp [h1]
  · simp [h2]

/-- **The stabilisation keeps the value.** -/
theorem kuperbergValue_stabilise {m n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0) (C : CrossingCode m n X)
    (g : ℕ) (ε : ℤˣ) : (C.stabilise ε).kuperbergValue k H (g + 1) = C.kuperbergValue k H g := by
  let e : Option X ≃ X ⊕ Fin 1 :=
    { toFun := fun x => x.elim (Sum.inr 0) Sum.inl
      invFun := Sum.elim some fun _ => none
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with x | x
        · rfl
        · exact congrArg Sum.inr (Subsingleton.elim _ _) }
  have hlist : ∀ {m : ℕ} (L : Fin m → List X),
      (List.ofFn (Fin.cons [none] fun i => (L i).map some : Fin (m + 1) → _)).map (List.map e) =
        [Sum.inr 0] :: (List.ofFn L).map (List.map Sum.inl) := fun L => by
    rw [List.ofFn_succ, List.map_cons, List.map_ofFn, List.map_ofFn]
    simp [e, Function.comp_def]
  have h1 : (C.stabilise ε).kuperbergContraction k H =
      C.kuperbergContraction k H * (Module.finrank k H : k) := by
    have h3 := codeValue_map_equiv (Module.finBasis k H) (dualLeftTrace k H) (leftTrace k H) e
      (List.ofFn (C.stabilise ε).lower) (List.ofFn (C.stabilise ε).upper)
      (Sum.elim C.sign fun _ => ε)
    have h4 : (Sum.elim C.sign fun _ => ε) ∘ e = (C.stabilise ε).sign :=
      funext fun x => by cases x <;> rfl
    rw [h4] at h3
    have h5 := contraction_stabilise (Module.finBasis k H)
      ((List.ofFn C.lower).map fun c => (dualLeftTrace k H, c))
      ((List.ofFn C.upper).map fun c => (leftTrace k H, c))
      (fun x => if C.sign x = 1 then LinearMap.id else HopfAlgebra.antipode k)
      (dualLeftTrace k H) (leftTrace k H)
      (if ε = 1 then LinearMap.id else HopfAlgebra.antipode k)
    rw [leftTrace_dualLeftTrace hS hd] at h5
    rw [kuperbergContraction, ← h3]
    refine Eq.trans ?_ h5
    change IsValue.codeValue _ _ _ ((List.ofFn (Fin.cons [none] fun i => (C.lower i).map some :
      Fin (m + 1) → _)).map (List.map e)) ((List.ofFn (Fin.cons [none] fun i =>
        (C.upper i).map some : Fin (n + 1) → _)).map (List.map e)) _ = _
    rw [hlist, hlist, IsValue.codeValue, List.map_cons, List.map_cons, contraction_cons]
    congr 1
    · simp [Function.comp_def]
    · simp [Function.comp_def]
    · exact funext fun x => by cases x <;> rfl
  rw [kuperbergValue, kuperbergValue, h1]
  have h2 : ((g + 1 : ℕ) : ℤ) - (m + 1 : ℕ) - (n + 1 : ℕ) = (g : ℤ) - m - n + (-1) := by
    push_cast
    ring
  rw [h2, zpow_add₀ hd, zpow_neg_one]
  field_simp

end Traces

section GroupAlgebra

variable {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]
  {m n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

/-- **For a group algebra the contraction counts solutions**: families of group elements, one for
each lower circle, such that every upper circle reads the unit, and `|G|` for every upper circle. -/
theorem kuperbergContraction_groupAlgebra (C : CrossingCode m n X) (idx : X → Fin m)
    (hidx : ∀ x, x ∈ C.lower (idx x)) :
    C.kuperbergContraction k (MonoidAlgebra k G) = (Fintype.card G : k) ^ n *
      (Finset.univ.filter fun u : Fin m → G =>
        ∀ j, ((C.upper j).map fun x => u (idx x) ^ (C.sign x : ℤ)).prod = 1).card := by
  rw [kuperbergContraction, show leftTrace k (MonoidAlgebra k G) = _ from traceMul_groupAlgebra,
    show dualLeftTrace k (MonoidAlgebra k G) = _ from dualTraceMul_groupAlgebra]
  exact codeValue_smul_coeffOne _ C.lower C.upper C.sign idx
    (fun i x => ⟨fun h => Sanity.eq_of_mem_lower C (hidx x) h, fun h => h ▸ hidx x⟩)
    C.nodup_lower C.nodup_upper C.exists_upper

/-- The value for a group algebra. -/
theorem kuperbergValue_groupAlgebra (hG : (Fintype.card G : k) ≠ 0) (C : CrossingCode m n X)
    (g : ℕ) (idx : X → Fin m) (hidx : ∀ x, x ∈ C.lower (idx x)) :
    C.kuperbergValue k (MonoidAlgebra k G) g = (Fintype.card G : k) ^ ((g : ℤ) - m) *
      (Finset.univ.filter fun u : Fin m → G =>
        ∀ j, ((C.upper j).map fun x => u (idx x) ^ (C.sign x : ℤ)).prod = 1).card := by
  rw [kuperbergValue, kuperbergContraction_groupAlgebra C idx hidx,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis G k), ← mul_assoc, ← zpow_natCast,
    ← zpow_add₀ hG, sub_add_cancel]

/-- The lens space `L(5, 2)` has as many homomorphisms to a cyclic group of order five as the group
has elements. -/
theorem kuperbergValue_lens :
    Sanity.lens.kuperbergValue ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 5))) 1 = 5 := by
  rw [kuperbergValue_groupAlgebra (by simp) _ _ (fun _ => 0) (by decide),
    (by decide : (Finset.univ.filter fun u : Fin 1 → Multiplicative (ZMod 5) => ∀ j,
      ((Sanity.lens.upper j).map fun x => u 0 ^ (Sanity.lens.sign x : ℤ)).prod = 1).card = 5)]
  norm_num

/-- Redundant circles do not change the value of the 3-sphere. -/
theorem kuperbergValue_redundant :
    Sanity.redundant.kuperbergValue ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) 1 = 1 ∧
      Sanity.redundant.swap.kuperbergValue ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) 1 = 1 := by
  constructor
  · rw [kuperbergValue_groupAlgebra (by simp) _ _ ![0, 0, 1] (by decide),
      (by decide : (Finset.univ.filter fun u : Fin 3 → Multiplicative (ZMod 2) => ∀ j,
        ((Sanity.redundant.upper j).map fun x =>
          u (![0, 0, 1] x) ^ (Sanity.redundant.sign x : ℤ)).prod = 1).card = 4)]
    norm_num
  · rw [kuperbergValue_groupAlgebra (by simp) _ _ (fun _ => 0) (by decide),
      (by decide : (Finset.univ.filter fun u : Fin 1 → Multiplicative (ZMod 2) => ∀ j,
        ((Sanity.redundant.swap.upper j).map fun x =>
          u 0 ^ (Sanity.redundant.swap.sign x : ℤ)).prod = 1).card = 1)]
    norm_num

theorem kuperbergValue_sphereCircle (hG : (Fintype.card G : k) ≠ 0) :
    sphereCircle.kuperbergValue k (MonoidAlgebra k G) 1 = Fintype.card G := by
  rw [kuperbergValue_groupAlgebra hG _ _ (fun _ => 0) (by decide)]
  simp [sphereCircle]

end GroupAlgebra

section Manifold

open scoped Manifold ContDiff

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The lists of the crossings of a Heegaard diagram of a manifold form a crossing code. -/
theorem exists_crossingCode {o : Manifold.Orientation I M} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X} {ε : X → ℤˣ}
    (h : Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    ∃ C : CrossingCode g g X, C.lower = lower ∧ C.upper = upper ∧ C.sign = ε := by
  obtain ⟨-, i, j, s, t, -, -, -, -, hl, hu⟩ := h
  have key : ∀ (L : Fin g → List X) (i : X → Fin g) (s : X → ℝ),
      (∀ i₀, (L i₀).Pairwise (fun x y => s x < s y) ∧ ∀ x, x ∈ L i₀ ↔ i x = i₀) →
      (List.ofFn L).flatten.Nodup := fun L i s h => by
    refine List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun a b hab x ha hb => ?_⟩
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hl
      exact (h a).1.imp fun h => ne_of_apply_ne s h.ne
    · exact hab.ne (((h a).2 x).1 ha ▸ ((h b).2 x).1 hb)
  exact ⟨⟨lower, upper, ε, key lower i s hl, key upper j t hu, fun x => ⟨i x, ((hl _).2 x).2 rfl⟩,
    fun x => ⟨j x, ((hu _).2 x).2 rfl⟩⟩, rfl, rfl, rfl⟩

/-- **The value of a manifold** is that of the code of any of its minimal Heegaard diagrams. -/
theorem isValue_iff {o : Manifold.Orientation I M} {z : k} : Kuperberg.IsValue k A o z ↔
    Hopf.IsInvolutory k A ∧ (Module.finrank k A : k) ≠ 0 ∧ Module.finrank ℝ E = 3 ∧
      CompactSpace M ∧ BoundarylessManifold I M ∧
      ∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (c : ℕ) (C : CrossingCode g g (Fin c)),
        Manifold3.IsHeegaardCode o H₁ H₂ α β C.lower C.upper C.sign ∧
          z = C.kuperbergValue k A g := by
  constructor
  · rintro ⟨hS, hd, h3, hc, hb, Λ, μ, hΛ, hμ, h1, n, b, g, H₁, H₂, α, β, c, lower, upper, ε, h, rfl⟩
    obtain ⟨C, rfl, rfl, rfl⟩ := exists_crossingCode h
    exact ⟨hS, hd, h3, hc, hb, g, H₁, H₂, α, β, c, C, h,
      (kuperbergValue_eq_codeValue hS hd hΛ hμ h1 b C).symm⟩
  · rintro ⟨hS, hd, h3, hc, hb, g, H₁, H₂, α, β, c, C, h, rfl⟩
    obtain ⟨Λ, μ, hΛ, -, hμ, -, -, -, h1⟩ := Hopf.exists_integral_pair_of_involutive hS hd
    exact ⟨hS, hd, h3, hc, hb, Λ, μ, hΛ, hμ, h1, _, Module.finBasis k A, g, H₁, H₂, α, β, c,
      C.lower, C.upper, C.sign, h, kuperbergValue_eq_codeValue hS hd hΛ hμ h1 _ C⟩

end Manifold

end Published3.CrossingCode.ValueSanity
