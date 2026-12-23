import Canon.Skein.QuantumTrace.SimpleCurve
import Canon.Skein.QuantumTorus.ChekhovFockTriangulated.Sanity

noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace SimpleCurveSanity

/-- `ϕ : K_Δ → ∏_T K_T` is injective: every edge is a side of some face. -/
theorem faceLatticeEmbedding_injective (Δ : CombinatorialTriangulation) :
    Function.Injective Δ.faceLatticeEmbedding := by
  intro k k' h
  refine Subtype.ext (funext fun e => ?_)
  have hc := Δ.card_side e
  have hne : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega
  obtain ⟨⟨⟨f, i⟩, hfi⟩⟩ := (Nat.card_ne_zero.1 hne).1
  have := congrArg (fun φ => (φ f).1 ((), i)) h
  simpa only [← hfi, faceLatticeEmbedding, LinearMap.pi_apply, LinearMap.coe_mk,
    AddHom.coe_mk] using this

/-- On the single triangle, `ϕ` of the corner map `k₀` (`0` on side `0`, `1` on sides `1, 2`) reads
`0` on side `0` and `1` on side `1`: `k_T(e_T) = k(e)` side by side, not rotated. -/
theorem faceLatticeEmbedding_cornerBalanced :
    ((disjointTriangles Unit).faceLatticeEmbedding (cornerBalanced () 0) ()).1 ((), 0) = 0 ∧
      ((disjointTriangles Unit).faceLatticeEmbedding (cornerBalanced () 0) ()).1 ((), 1) = 1 := by
  refine ⟨?_, ?_⟩ <;> rfl

variable {Δ : CombinatorialTriangulation}

/-- The left–right word:
`Tr(L S(x_a) R S(x_b)) = x_a^{½}x_b^{½} + x_a^{-½}x_b^{½} + x_a^{-½}x_b^{-½}`, the once-punctured
torus trace of Hiatt's Proposition 8 with `a` exited on the left. -/
theorem crossingWordTrace_left_right (f g : Δ.Face) :
    Δ.crossingWordTrace ![(f, 0, 2), (g, 0, 1)] =
      AddMonoidAlgebra.single (Pi.single (Δ.side f 2) 1 + Pi.single (Δ.side g 1) 1) 1 +
      AddMonoidAlgebra.single (Pi.single (Δ.side f 2) (-1) + Pi.single (Δ.side g 1) 1) 1 +
      AddMonoidAlgebra.single (Pi.single (Δ.side f 2) (-1) + Pi.single (Δ.side g 1) (-1)) 1 := by
  simp only [crossingWordTrace, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd, List.ofFn_succ,
    crossingMatrix, Fin.isValue, Fin.cast_eq_self, Matrix.cons_val_zero, ↓reduceIte,
    Int.negOnePow_zero, Units.val_one, Int.reduceNeg, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.reduceEq, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.trace_fin_two, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
    Fin.sum_univ_two, Int.cast_one, one_mul, Matrix.cons_val_one, Matrix.diagonal_apply_eq, ne_eq,
    one_ne_zero, not_false_eq_true, Matrix.diagonal_apply_ne, mul_zero, add_zero,
    AddMonoidAlgebra.single_mul_single, zero_ne_one, Int.cast_zero, zero_mul]

/-- A curve meeting an edge has no empty crossing word. -/
theorem not_isCrossingWord_nil {X : Type*} [TopologicalSpace X] (T : Δ.IdealRealization X)
    (α : Set X) (e : Δ.Edge) (x : X) (hx : x ∈ α ∩ T.edge e)
    (w : Fin 0 → Δ.Face × Fin 3 × Fin 3) : ¬T.IsCrossingWord α w := by
  rintro (⟨-, hd⟩ | ⟨γ, t, -, -, -, -, h0, h1, -⟩)
  · exact Set.disjoint_left.1 (hd e) hx.1 hx.2
  · have h := h1
    rw [show Fin.last 0 = 0 from rfl, h0] at h
    exact absurd (congrArg Subtype.val h) (by norm_num)

/-- Non-instance: the tangent word `(f, 0, 1), (f, 1, 0)` (an arc touching side `1` of `f` and
returning into `f`, as a circle inscribed in `f` tangent to its sides `0` and `1` would read) is
a crossing word of no set: letter `0` exits by `(f, 1)` and letter `1` enters by the same side,
so the curve does not cross the edge. -/
theorem not_isCrossingWord_tangent {X : Type*} [TopologicalSpace X] (T : Δ.IdealRealization X)
    (α : Set X) (f : Δ.Face) :
    ¬T.IsCrossingWord α ![(f, (0 : Fin 3), (1 : Fin 3)), (f, 1, 0)] := by
  rintro (⟨h, -⟩ | ⟨γ, t, -, -, -, -, -, -, -, hw⟩)
  · exact absurd h (by decide)
  · exact (hw 0).2.2.1 rfl

/-- A crossing word of the empty curve is empty, with trace polynomial `2`. -/
theorem crossingWordTrace_of_empty {X : Type*} [TopologicalSpace X] (T : Δ.IdealRealization X)
    (h : X ≃ₜ X) {n : ℕ} (w : Fin n → Δ.Face × Fin 3 × Fin 3)
    (hw : T.IsCrossingWord (h '' ∅) w) : Δ.crossingWordTrace w = 2 := by
  rcases hw with ⟨rfl, -⟩ | ⟨γ, t, -, -, hr, -⟩
  · simp only [crossingWordTrace, Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg,
      List.ofFn_zero, List.prod_nil, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  · have : γ 0 ∈ h '' (∅ : Set X) := hr ▸ mem_range_self 0
    simp only [image_empty, mem_empty_iff_false] at this

/-- The empty curve reads the empty word: its classical trace polynomial is `Tr 1 = 2`. -/
theorem traceLaurent_empty {X : Type*} [TopologicalSpace X] (T : Δ.IdealRealization X) :
    T.traceLaurent ∅ = 2 := by
  have hex : ∃ (h : X ≃ₜ X) (n : ℕ) (w : Fin n → Δ.Face × Fin 3 × Fin 3),
      (Homeomorph.refl X).IsotopicB h ∧ T.IsCrossingWord (h '' ∅) w :=
    ⟨Homeomorph.refl X, 0, Fin.elim0, ⟨.refl _, fun _ => (Homeomorph.refl X).isHomeomorph⟩,
      Or.inl ⟨rfl, fun _ => by
        simp only [Homeomorph.refl_apply, id_eq, image_empty, empty_disjoint]⟩⟩
  rw [IdealRealization.traceLaurent, dif_pos hex]
  exact crossingWordTrace_of_empty T _ _ hex.choose_spec.choose_spec.choose_spec.2

/-- Hiatt's Weyl coefficient: `[Z_a Z_b] = q^{-σ_{ab}/4} Z_a Z_b` (`ω = q^{1/4}`). -/
theorem weylQuantization_pair (R : Type*) [CommRing R] (ω : Rˣ) (a b : Δ.Edge) :
    Δ.weylQuantization R ω (AddMonoidAlgebra.single (Pi.single a 1 + Pi.single b 1) 1) =
      ((ω ^ (-(-Δ.weilPetersson) (Pi.single a 1) (Pi.single b 1)) : Rˣ) : R) •
        (LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) (Pi.single a 1) *
          LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) (Pi.single b 1)) := by
  have hrel : LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) (Pi.single a 1) *
      LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) (Pi.single b 1) =
      algebraMap R _ ↑(ω ^ (-Δ.weilPetersson) (Pi.single a 1) (Pi.single b 1)) *
        LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson)
          (Pi.single a 1 + Pi.single b 1) := by
    unfold LinearMap.BilinForm.QuantumTorus.monomial
    rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨_, _, rfl, rfl⟩)
  rw [hrel, ← Algebra.smul_def, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_smul,
    show AddMonoidAlgebra.single (Pi.single a 1 + Pi.single b 1 : Δ.Edge → ℤ) (1 : ℤ) =
      AddMonoidAlgebra.basis (Δ.Edge → ℤ) ℤ (Pi.single a 1 + Pi.single b 1) from rfl,
    weylQuantization, Module.Basis.constr_basis]

/-- `Z_{v₀} ⋯ Z_{v_{r-1}} = ω^{Σ_{j<l} (v_j, v_l)} Z_{v₀ + ⋯ + v_{r-1}}` in the quantum
torus of a lattice, by induction on `r` from `Z_a Z_b = ω^{(a,b)} Z_{a+b}` and `Z_0 = 1`. -/
theorem ofFn_prod_monomial {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] (ω : Rˣ)
    (B : LinearMap.BilinForm ℤ E) {r : ℕ} (v : Fin r → E) :
    (List.ofFn fun j => LinearMap.BilinForm.QuantumTorus.monomial R ω B (v j)).prod =
      ((ω ^ (∑ j, ∑ l, if j < l then B (v j) (v l) else 0) : Rˣ) : R) •
        LinearMap.BilinForm.QuantumTorus.monomial R ω B (∑ j, v j) := by
  induction r with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, Fin.sum_univ_zero, Fin.sum_univ_zero, zpow_zero,
      Units.val_one, one_smul, ChekhovFockTriangulatedSanity.monomial_zero]
  | succ r ih =>
    have hS : (∑ j : Fin (r + 1), ∑ l : Fin (r + 1), if j < l then B (v j) (v l) else 0) =
        B (v 0) (∑ j : Fin r, v j.succ) +
          ∑ j : Fin r, ∑ l : Fin r, if j < l then B (v j.succ) (v l.succ) else 0 := by
      simp only [Fin.sum_univ_succ, if_false, Fin.succ_pos, if_true,
        Fin.not_lt_zero, Fin.succ_lt_succ_iff, zero_add, map_sum]
    rw [List.ofFn_succ, List.prod_cons, ih (fun j => v j.succ), mul_smul_comm,
      ChekhovFockTriangulatedSanity.monomial_mul, smul_smul, hS, zpow_add, Units.val_mul,
      mul_comm, Fin.sum_univ_succ]

/-- The Weil–Petersson form is antisymmetric. -/
theorem weilPetersson_swap (k l : Δ.Edge → ℤ) : Δ.weilPetersson l k = -Δ.weilPetersson k l := by
  simp only [weilPetersson, LinearMap.BilinForm.sum_apply, LinearMap.sub_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.proj_apply,
    ← Finset.sum_neg_distrib, neg_sub]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- `Z_a^n = Z_{n a}` in `T^ω_λ`, since `σ(a, a) = 0`. -/
theorem monomial_pow (R : Type*) [CommRing R] (ω : Rˣ) (a : Δ.Edge → ℤ) (n : ℕ) :
    LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) a ^ n =
      LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) (n • a) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, ChekhovFockTriangulatedSanity.monomial_zero]
  | succ n ih =>
    have h0 : (-Δ.weilPetersson) (n • a) a = 0 := by
      have hs : Δ.weilPetersson a a = 0 := by linarith [weilPetersson_swap (Δ := Δ) a a]
      rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, LinearMap.neg_apply,
        LinearMap.neg_apply, hs, neg_zero, smul_zero]
    rw [pow_succ, ih, ChekhovFockTriangulatedSanity.monomial_mul, h0, zpow_zero, Units.val_one,
      one_smul, succ_nsmul]

/-- Hiatt's Weyl ordering (Definition 13) for any number of factors, in lattice vectors:
`[Z_{v₀} ⋯ Z_{v_{r-1}}] = ω^{-Σ_{j<l} σ(v_j, v_l)} Z_{v₀} ⋯ Z_{v_{r-1}}`, `σ = -weilPetersson`,
`ω = q^{1/4}` (so `q^w`, `w = -¼ Σ_{j<l} σ_{i_j i_l}`), is the image of `x^{(v₀ + ⋯)/2}`; the
`v_j` may be negative or repeated. -/
theorem weylQuantization_ofFn (R : Type*) [CommRing R] (ω : Rˣ) {r : ℕ}
    (v : Fin r → Δ.Edge → ℤ) :
    Δ.weylQuantization R ω (AddMonoidAlgebra.single (∑ j, v j) 1) =
      ((ω ^ (-∑ j, ∑ l, if j < l then (-Δ.weilPetersson) (v j) (v l) else 0) : Rˣ) : R) •
        (List.ofFn fun j =>
          LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) (v j)).prod := by
  rw [ofFn_prod_monomial, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_smul,
    show AddMonoidAlgebra.single (∑ j, v j : Δ.Edge → ℤ) (1 : ℤ) =
      AddMonoidAlgebra.basis (Δ.Edge → ℤ) ℤ (∑ j, v j) from rfl,
    weylQuantization, Module.Basis.constr_basis]

/-- The same as the library's Weyl ordering `weylOrder` of the `Z_{v_j}` with
`a_{jl} = σ(v_j, v_l)`, `Z_{v_j} Z_{v_l} = ω^{2 σ(v_j, v_l)} Z_{v_l} Z_{v_j}`. -/
theorem weylQuantization_eq_weylOrder (R : Type*) [CommRing R] (ω : Rˣ) {r : ℕ}
    (v : Fin r → Δ.Edge → ℤ) :
    Δ.weylQuantization R ω (AddMonoidAlgebra.single (∑ j, v j) 1) =
      weylOrder ω (fun j => LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) (v j))
        (fun j l => (-Δ.weilPetersson) (v j) (v l)) := by
  simp only [weylOrder, Skein.weylOrdering, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  exact weylQuantization_ofFn R ω v

/-- The order's form: for edges `e₀, …, e_{r-1}` (repeats allowed), `k = Σ_j e_j` and
`x^{k/2} ↦ ω^{-Σ_{j<l} σ(e_j, e_l)} Z_{e₀} ⋯ Z_{e_{r-1}}`. -/
theorem weylQuantization_edges (R : Type*) [CommRing R] (ω : Rˣ) {r : ℕ} (e : Fin r → Δ.Edge) :
    Δ.weylQuantization R ω (AddMonoidAlgebra.single (∑ j, Pi.single (e j) 1) 1) =
      ((ω ^ (-∑ j, ∑ l, if j < l then
          (-Δ.weilPetersson) (Pi.single (e j) 1) (Pi.single (e l) 1) else 0) : Rˣ) : R) •
        (List.ofFn fun j => LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson)
          (Pi.single (e j) 1)).prod :=
  weylQuantization_ofFn R ω fun j => Pi.single (e j) 1

/-- With exponents: `x^{(Σ_j k_j e_j)/2} ↦ ω^{-Σ_{j<l} k_j k_l σ(e_j, e_l)} Z_{e₀}^{k₀} ⋯`, for
natural `k_j` (negative ones: `weylQuantization_ofFn` with `v_j = k_j e_j`). -/
theorem weylQuantization_edges_pow (R : Type*) [CommRing R] (ω : Rˣ) {r : ℕ}
    (e : Fin r → Δ.Edge) (k : Fin r → ℕ) :
    Δ.weylQuantization R ω (AddMonoidAlgebra.single (∑ j, k j • Pi.single (e j) 1) 1) =
      ((ω ^ (-∑ j, ∑ l, if j < l then ((k j * k l : ℕ) : ℤ) *
          (-Δ.weilPetersson) (Pi.single (e j) 1) (Pi.single (e l) 1) else 0) : Rˣ) : R) •
        (List.ofFn fun j => LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson)
          (Pi.single (e j) 1) ^ k j).prod := by
  have hX : (∑ j, ∑ l, if j < l then
      (-Δ.weilPetersson) (k j • Pi.single (e j) 1) (k l • Pi.single (e l) 1) else 0) =
      ∑ j, ∑ l, if j < l then ((k j * k l : ℕ) : ℤ) *
        (-Δ.weilPetersson) (Pi.single (e j) 1) (Pi.single (e l) 1) else 0 := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
      ring
    · rfl
  rw [weylQuantization_ofFn, hX]
  simp only [monomial_pow]

/-- Hiatt's relation (1.1) `Z_i Z_j = q^{σ_ij/2} Z_j Z_i` at `q = ω⁴`:
`Z_a Z_b = ω^{2σ(a,b)} Z_b Z_a` in `T^ω_λ`, `σ = -weilPetersson`. -/
theorem monomial_commute (R : Type*) [CommRing R] (ω : Rˣ) (a b : Δ.Edge → ℤ) :
    LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) a *
        LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) b =
      ((ω ^ (2 * (-Δ.weilPetersson) a b) : Rˣ) : R) •
        (LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) b *
          LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) a) := by
  rw [ChekhovFockTriangulatedSanity.monomial_mul, ChekhovFockTriangulatedSanity.monomial_mul,
    smul_smul, ← Units.val_mul, ← zpow_add, add_comm b a, LinearMap.neg_apply, LinearMap.neg_apply,
    LinearMap.neg_apply, LinearMap.neg_apply, weilPetersson_swap b a]
  congr 3
  ring

/-- Dictionary: Hiatt's `σ_ij` is `σ = -weilPetersson`. On the triangle, side `1` comes before
side `0` counter-clockwise at their common vertex, and `σ(side 1, side 0) = +1`, so
`Z₁ Z₀ = ω² Z₀ Z₁ = q^{1/2} Z₀ Z₁`, Hiatt's triangle relation. -/
theorem sigma_single_triangle :
    (-(disjointTriangles Unit).weilPetersson) (Pi.single ((), 1) 1) (Pi.single ((), 0) 1) = 1 := by
  decide

/-- Inside the domain, three distinct edges: on the triangle,
`σ(0,1) + σ(0,2) + σ(1,2) = -1 + 1 - 1 = -1`, so `[Z₀ Z₁ Z₂] = ω^{+1} Z₀ Z₁ Z₂`. -/
theorem weylQuantization_triangle (R : Type*) [CommRing R] (ω : Rˣ) :
    (disjointTriangles Unit).weylQuantization R ω (AddMonoidAlgebra.single
        (Pi.single ((disjointTriangles Unit).side () 0) 1 +
          Pi.single ((disjointTriangles Unit).side () 1) 1 +
          Pi.single ((disjointTriangles Unit).side () 2) 1) 1) =
      (ω : R) • (LinearMap.BilinForm.QuantumTorus.monomial R ω
          (-(disjointTriangles Unit).weilPetersson)
          (Pi.single ((disjointTriangles Unit).side () 0) 1) *
        LinearMap.BilinForm.QuantumTorus.monomial R ω
          (-(disjointTriangles Unit).weilPetersson)
          (Pi.single ((disjointTriangles Unit).side () 1) 1) *
        LinearMap.BilinForm.QuantumTorus.monomial R ω
          (-(disjointTriangles Unit).weilPetersson)
          (Pi.single ((disjointTriangles Unit).side () 2) 1)) := by
  have h := weylQuantization_edges R ω ((disjointTriangles Unit).side ())
  have hs : (-∑ j : Fin 3, ∑ l : Fin 3, if j < l then
      (-(disjointTriangles Unit).weilPetersson)
        (Pi.single ((disjointTriangles Unit).side () j) 1)
        (Pi.single ((disjointTriangles Unit).side () l) 1) else 0) = 1 := by
    decide
  rw [hs, zpow_one] at h
  simpa only [Fin.sum_univ_three, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_one, mul_assoc] using h

/-- Inside the domain, a negative exponent: on the triangle, `σ(-side 0, side 1) = +1`, so
`x^{(-e₀ + e₁)/2} ↦ ω^{-1} Z_{-e₀} Z_{e₁}`. -/
theorem weylQuantization_triangle_neg (R : Type*) [CommRing R] (ω : Rˣ) :
    (disjointTriangles Unit).weylQuantization R ω (AddMonoidAlgebra.single
        (-Pi.single ((disjointTriangles Unit).side () 0) 1 +
          Pi.single ((disjointTriangles Unit).side () 1) 1) 1) =
      ((ω⁻¹ : Rˣ) : R) • (LinearMap.BilinForm.QuantumTorus.monomial R ω
          (-(disjointTriangles Unit).weilPetersson)
          (-Pi.single ((disjointTriangles Unit).side () 0) 1) *
        LinearMap.BilinForm.QuantumTorus.monomial R ω
          (-(disjointTriangles Unit).weilPetersson)
          (Pi.single ((disjointTriangles Unit).side () 1) 1)) := by
  have h := weylQuantization_ofFn R ω
    ![-Pi.single ((disjointTriangles Unit).side () 0) 1,
      Pi.single ((disjointTriangles Unit).side () 1) 1]
  have hs : (-∑ j : Fin 2, ∑ l : Fin 2, if j < l then
      (-(disjointTriangles Unit).weilPetersson)
        (![-Pi.single ((disjointTriangles Unit).side () 0) 1,
          Pi.single ((disjointTriangles Unit).side () 1) 1] j)
        (![-Pi.single ((disjointTriangles Unit).side () 0) 1,
          Pi.single ((disjointTriangles Unit).side () 1) 1] l) else 0) = -1 := by
    decide
  rw [hs, zpow_neg_one] at h
  simpa only [Fin.sum_univ_two, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.succ_zero_eq_one,
    mul_one] using h

/-- At the edge of the domain, a repeated edge: `σ(e, e) = 0`, so `[Z_e Z_e] = Z_e Z_e`. -/
theorem weylQuantization_repeat (R : Type*) [CommRing R] (ω : Rˣ) (e : Δ.Edge) :
    Δ.weylQuantization R ω (AddMonoidAlgebra.single (Pi.single e 1 + Pi.single e 1) 1) =
      LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) (Pi.single e 1) *
        LinearMap.BilinForm.QuantumTorus.monomial R ω (-Δ.weilPetersson) (Pi.single e 1) := by
  rw [← pow_two, monomial_pow, two_nsmul,
    show AddMonoidAlgebra.single (Pi.single e 1 + Pi.single e 1 : Δ.Edge → ℤ) (1 : ℤ) =
      AddMonoidAlgebra.basis (Δ.Edge → ℤ) ℤ (Pi.single e 1 + Pi.single e 1) from rfl,
    weylQuantization, Module.Basis.constr_basis]

/-- At the edge of the domain, no factor (`r = 0`): `x^0 ↦ 1`. -/
theorem weylQuantization_zero (R : Type*) [CommRing R] (ω : Rˣ) :
    Δ.weylQuantization R ω (AddMonoidAlgebra.single 0 1) = 1 := by
  rw [show AddMonoidAlgebra.single (0 : Δ.Edge → ℤ) (1 : ℤ) =
      AddMonoidAlgebra.basis (Δ.Edge → ℤ) ℤ 0 from rfl,
    weylQuantization, Module.Basis.constr_basis, ChekhovFockTriangulatedSanity.monomial_zero]

/-- Hiatt's turn matrices (p. 5) against the sign of `σ`: the left turn `L = !![1, 1; 0, 1]` is
the passage in by side `0`, out by side `2` (`j = i + 2`), where `σ(entry, exit) = +1`; the right
turn `R = !![1, 0; 1, 1]` is out by side `1`, where `σ(entry, exit) = -1`. -/
theorem left_turn_sigma :
    crossingMatrix 0 2 0 = !![1, 1; 0, 1] ∧ crossingMatrix 0 1 0 = !![1, 0; 1, 1] ∧
    (-(disjointTriangles Unit).weilPetersson) (Pi.single ((), 0) 1) (Pi.single ((), 2) 1) = 1 ∧
    (-(disjointTriangles Unit).weilPetersson) (Pi.single ((), 0) 1) (Pi.single ((), 1) 1) = -1 := by
  decide

/-- If `r` relates only points failing `p`, a point satisfying `p` is `EqvGen r`-related
only to itself. -/
theorem eqvGen_eq_of_forall_not {Y : Type*} {r : Y → Y → Prop} {p : Y → Prop}
    (hr : ∀ a b, r a b → ¬p a ∧ ¬p b) {a b : Y} (h : Relation.EqvGen r a b) :
    (p a → a = b) ∧ (p b → a = b) := by
  induction h with
  | rel a b hab => exact ⟨fun h => ((hr a b hab).1 h).elim, fun h => ((hr a b hab).2 h).elim⟩
  | refl => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | symm a b _ ih => exact ⟨fun h => (ih.2 h).symm, fun h => (ih.1 h).symm⟩
  | trans a b c _ _ ih₁ ih₂ =>
    exact ⟨fun h => (ih₁.1 h).trans (ih₂.1 (ih₁.1 h ▸ h)),
      fun h => (ih₁.2 ((ih₂.2 h).symm ▸ h)).trans (ih₂.2 h)⟩

/-- A point of a side of the triangle has a zero barycentric coordinate. -/
theorem not_forall_pos_triangleEdge (i : Fin 3) (t : I) : ¬∀ j, 0 < (triangleEdge i t).1 j := by
  intro h
  have := h (i + 2)
  fin_cases i <;>
    simp only [triangleEdge, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add,
      Fin.reduceAdd, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, ne_eq, Fin.reduceEq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero,
      add_zero, lt_self_iff_false] at this

/-- A point of an open face lies on no edge. -/
theorem not_mem_edge_of_forall_pos {X : Type*} [TopologicalSpace X] (T : Δ.IdealRealization X)
    (x : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) (hx : ∀ j, 0 < x.2.1.1 j)
    (e : Δ.Edge) : T.toFun x ∉ T.edge e := by
  rintro ⟨y, hyx, i, t, -, hy⟩
  have hyx' := (eqvGen_eq_of_forall_not (p := fun z => ∀ j, 0 < z.2.1.1 j) (fun a b hab => by
    obtain ⟨-, -, i', j', t', -, -, -, ha, -, hb⟩ := hab
    exact ⟨ha ▸ not_forall_pos_triangleEdge i' t', hb ▸ not_forall_pos_triangleEdge j' _⟩)
    ((T.apply_eq_iff y x).1 hyx)).2 hx
  exact not_forall_pos_triangleEdge i t (hy ▸ hyx' ▸ hx)

/-- In-domain degenerate case, on words: a simple closed curve lying in one open face reads only
the empty crossing word, of trace `Tr 1 = 2`. -/
theorem crossingWordTrace_of_subset_openFace {X : Type*} [TopologicalSpace X]
    (T : Δ.IdealRealization X) (α : Set X) (_hα : α ∈ simpleClosedCurves X) (f : Δ.Face)
    (hf : α ⊆ T.toFun '' {x | x.1 = f ∧ ∀ j, 0 < x.2.1.1 j}) {n : ℕ}
    (w : Fin n → Δ.Face × Fin 3 × Fin 3) (hw : T.IsCrossingWord α w) :
    Δ.crossingWordTrace w = 2 := by
  rcases hw with ⟨rfl, -⟩ | ⟨γ, t, -, -, hr, -, h0, -, hpre, -⟩
  · simp only [crossingWordTrace, Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg,
      List.ofFn_zero, List.prod_nil, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  · have hα0 : γ 0 ∈ α := hr ▸ mem_range_self 0
    have he : (0 : I) ∈ γ ⁻¹' ⋃ e, T.edge e := hpre ▸ ⟨0, h0⟩
    obtain ⟨e, he⟩ := mem_iUnion.1 he
    obtain ⟨x, ⟨-, hx⟩, hxγ⟩ := hf hα0
    exact (not_mem_edge_of_forall_pos T x hx e (hxγ ▸ he)).elim

end SimpleCurveSanity
