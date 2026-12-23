import Canon.Skein.Cluster.FockGoncharov.ClusterComplex.Transport

noncomputable section

namespace ClusterEnsemble.TransportSanity

open ClusterEnsemble Seed

/-- Linear `A₃`: `ε = [[0,1,0],[-1,0,1],[0,-1,0]]`, nothing frozen.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a3 : Seed (Fin 3) where
  frozen := ∅
  ε := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
  ε_int i j _ := ⟨(!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) i j, by
    fin_cases i <;> fin_cases j <;> simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The mutable index `i` of `a3`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a3k (i : Fin 3) : {k // k ∉ a3.frozen} := ⟨i, fun h => h⟩

/-- The mutable indices of `a3` are told apart by their values.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
@[simp] theorem a3k_inj (i j : Fin 3) : a3k i = a3k j ↔ i = j :=
  ⟨fun h => congrArg Subtype.val h, fun h => h ▸ rfl⟩

/-- The generator `s_i` of `W` for `a3`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
abbrev g3 (i : Fin 3) : a3.Simplex := a3.mutationCoxeterMatrix.simple (a3k i)

/-- `A₁`: one mutable vertex, `ε = 0`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a1 : Seed (Fin 1) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by simp

/-- The mutable index of `a1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a1k : {k // k ∉ a1.frozen} := ⟨0, fun h => h⟩

/-- The generator `s₀` of `W` for `a1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
abbrev g1 : a1.Simplex := a1.mutationCoxeterMatrix.simple a1k

/-- Two frozen vertices, `ε = 0`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def fp : Seed (Fin 2) where
  frozen := Set.univ
  ε := 0
  ε_int _ _ h := absurd ⟨trivial, trivial⟩ h
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by simp

/-- `s₀` cancels the leading `0` of `[0, 1]`; `s₂` is prepended to it. A reading that appends
letters at the right end would give `[0, 1, 2]` for the second.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem wordStep_a3 : a3.wordStep (a3k 0) [a3k 0, a3k 1] = [a3k 1] ∧
    a3.wordStep (a3k 2) [a3k 0, a3k 1] = [a3k 2, a3k 0, a3k 1] := by
  refine ⟨?_, ?_⟩ <;> simp [wordStep]

/-- `[0, 1, 0]` is a reduced word of `a3`, `[0, 0]` is not.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem reducedWord_a3 : (∃ L : a3.ReducedWord, L.1 = [a3k 0, a3k 1, a3k 0]) ∧
    ¬ ∃ L : a3.ReducedWord, L.1 = [a3k 0, a3k 0] := by
  refine ⟨⟨⟨[a3k 0, a3k 1, a3k 0], ?_⟩, rfl⟩, ?_⟩
  · simp [List.isChain_cons_cons]
  · rintro ⟨⟨L, hL⟩, rfl⟩
    exact (List.isChain_cons_cons.1 hL).1 rfl

/-- The involution `wordPerm 1` on `[2]`: once `[1, 2]`, twice `[2]` again.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem wordPerm_a3 :
    (a3.wordPerm (a3k 1) ⟨[a3k 2], List.IsChain.singleton _⟩).1 = [a3k 1, a3k 2] ∧
    (a3.wordPerm (a3k 1) (a3.wordPerm (a3k 1) ⟨[a3k 2], List.IsChain.singleton _⟩)).1 =
      [a3k 2] := by
  refine ⟨?_, ?_⟩
  · simp [wordPerm, wordStep]
  · simp [wordPerm, wordStep]

/-- `W` acts on words on the LEFT: `s₀ s₂ · [2, 1] = s₀ · [1] = [0, 1]`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem wordAction_a3 :
    (a3.wordAction (g3 0 * g3 2) ⟨[a3k 2, a3k 1], by simp [List.isChain_cons_cons]⟩).1 =
      [a3k 0, a3k 1] := by
  simp only [map_mul, Equiv.Perm.mul_apply, wordAction_simple_eq]
  simp [wordPerm, wordStep]

/-- The normal form of `s₀ s₁ s₁ s₂` is `[0, 2]` (a right-handed reading gives `[2, 0]`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem normalForm_a3 : a3.normalForm (g3 0 * g3 1 * g3 1 * g3 2) = [a3k 0, a3k 2] := by
  simp only [normalForm, map_mul, Equiv.Perm.mul_apply, wordAction_simple_eq]
  simp [wordPerm, wordStep]

/-- The normal form of `s₁ s₂ s₁` is `[1, 2, 1]`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem normalForm_a3_121 : a3.normalForm (g3 1 * g3 2 * g3 1) = [a3k 1, a3k 2, a3k 1] := by
  simp only [normalForm, map_mul, Equiv.Perm.mul_apply, wordAction_simple_eq]
  simp [wordPerm, wordStep]

/-- `⋂_{j ≠ 1} W_{≠j} ⊆ {1, s₁}` at `a3`: `s₁ s₂ s₁` does not lie in both `W_{≠0}` and `W_{≠2}`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a3_not_mem_inter :
    ¬ ∀ j : Fin 3, j ≠ 1 → g3 1 * g3 2 * g3 1 ∈ a3.vertexStabilizer j := by
  intro h
  rcases a3.eq_one_or_eq_simple_of_mem h with h1 | ⟨k', -, h1⟩
  · have e := congrArg a3.normalForm h1
    rw [normalForm_a3_121, normalForm, map_one, Equiv.Perm.one_apply] at e
    exact List.cons_ne_nil _ _ e
  · have e := congrArg a3.normalForm h1
    rw [normalForm_a3_121, normalForm_simple] at e
    simp at e

/-- The generator `s₁` does lie in `W_{≠0} ∩ W_{≠2}`: the second case of the lemma occurs.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a3_simple_mem_inter : ∀ j : Fin 3, j ≠ 1 → g3 1 ∈ a3.vertexStabilizer j :=
  fun _ hj => Subgroup.subset_closure ⟨a3k 1, Ne.symm hj, rfl⟩

/-- The top simplices `s₀` and `s₁` of `S` for `a3` have different facets.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a3_facet_ne : a3.facet (g3 0) ≠ a3.facet (g3 1) := by
  refine a3.facet_injective.ne fun h => ?_
  have e := congrArg a3.normalForm h
  rw [normalForm_simple, normalForm_simple] at e
  simp at e

/-- If every mutation fixes `ε`, then `ε_w = ε` for all `w`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem exchangeMatrixAt_eq_of_fixed {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)
    (h : ∀ k : {k // k ∉ s.frozen}, matrixMutation (k : I) s.ε = s.ε) (w : s.Simplex) :
    s.exchangeMatrixAt w = s.ε := by
  rw [exchangeMatrixAt]
  generalize w⁻¹ = u
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_left
    (p := fun u => s.mutationAction u s.ε = s.ε) u (by rw [map_one]; rfl) fun u i ih => ?_
  beta_reduce at ih ⊢
  rw [map_mul, Equiv.Perm.mul_apply, ih, CoxeterMatrix.toCoxeterSystem_simple,
    mutationAction_simple_eq, h]

/-- Left multiplication by `u ∈ W` on the vertices of `S`: `w W_{≠j} ↦ u w W_{≠j}`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21–22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def leftMul {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) (u : s.Simplex) :
    Equiv.Perm s.Vertex :=
  Equiv.sigmaCongrRight fun _ => MulAction.toPerm u

/-- `leftMul u (vertex w j) = vertex (u w) j`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem leftMul_vertex {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) (u w : s.Simplex)
    (j : I) : leftMul s u (s.vertex w j) = s.vertex (u * w) j :=
  rfl

/-- If every mutation fixes `ε`, left multiplication lies in `D` (by the converse criterion).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem leftMul_mem {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)
    (h : ∀ k : {k // k ∉ s.frozen}, matrixMutation (k : I) s.ε = s.ε) (u : s.Simplex) :
    leftMul s u ∈ s.exchangeStabilizer :=
  mem_exchangeStabilizer_of (τ := (u * ·)) (σ := 1) _
    (fun w => ⟨u⁻¹ * w, mul_inv_cancel_left u w⟩) (fun _ _ => rfl)
    fun w a b => by rw [exchangeMatrixAt_eq_of_fixed s h, exchangeMatrixAt_eq_of_fixed s h]; rfl

/-- Every mutation fixes the zero matrix of `a1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_fixed : ∀ k : {k // k ∉ a1.frozen}, matrixMutation (k : Fin 1) a1.ε = a1.ε :=
  fun _ => by ext; simp [matrixMutation, a1]

/-- Left multiplication by `s₀` as an element of `D` for `a1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def d1 : a1.exchangeStabilizer := ⟨leftMul a1 g1, leftMul_mem a1 a1_fixed g1⟩

/-- `d1` carries the initial simplex to `s₀` (a reading with `transportSimplex d w = w` fails).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem transportSimplex_d1 : transportSimplex d1 1 = g1 ∧ transportSimplex d1 g1 = 1 := by
  refine ⟨transportSimplex_eq_of_apply d1 fun j => ⟨j, ?_⟩,
    transportSimplex_eq_of_apply d1 fun j => ⟨j, ?_⟩⟩
  · change leftMul a1 g1 (a1.vertex 1 j) = _
    rw [leftMul_vertex, mul_one]
  · change leftMul a1 g1 (a1.vertex g1 j) = _
    have hs : g1 * g1 = 1 := by
      rw [g1, ← CoxeterMatrix.toCoxeterSystem_simple]
      exact CoxeterSystem.simple_mul_simple_self _ _
    rw [leftMul_vertex, hs]

/-- `d1` keeps the decoration: `decorationPerm d1 = 1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem decorationPerm_d1 : decorationPerm d1 = 1 :=
  decorationPerm_eq_of_apply d1 (w := 1) (w' := g1) fun j => by
    change leftMul a1 g1 (a1.vertex 1 j) = _
    rw [leftMul_vertex, mul_one]
    rfl

/-- The neighbour `1 · s₀ = s₀` of the initial simplex is carried to the neighbour `s₀ s₀ = 1`
of `transportSimplex d1 1 = s₀`, across the face `σ 0 = 0`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem transportSimplex_mul_simple_d1 :
    ∃ k' : {k // k ∉ a1.frozen}, (k' : Fin 1) = decorationPerm d1 a1k ∧
      transportSimplex d1 (1 * g1) = transportSimplex d1 1 * a1.mutationCoxeterMatrix.simple k' :=
  transportSimplex_mul_simple d1 1 a1k

/-- The generic A-coordinate of `a1` at the vertex of `s₀` is `2/X₀` (`A A' = 1 + 1`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_genericA_g1 :
    a1.genericAAssignment (a1.vertex g1 0) =
      2 / algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
        (MvPolynomial.X 0) := by
  set F := FractionRing (MvPolynomial (Fin 1) ℤ)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) F
  obtain ⟨h0, -, -, -, -, hX⟩ := positiveCone_props (Fin 1)
  have hx0 : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) ≠ 0 :=
    fun h => h0 (h ▸ hX 0)
  have htwo : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap (MvPolynomial (Fin 1) ℤ) F 2 from (map_ofNat _ 2).symm]
    exact (map_ne_zero_iff _ hinj).2 two_ne_zero
  have hs : g1⁻¹ = g1 := a1.mutationCoxeterMatrix.toCoxeterSystem.inv_simple _
  set x : Fin 1 → F := fun j => algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X j)
  have hN : aNumerator F (0 : Fin 1) (a1.ε, x) = 2 := by
    simp [aNumerator, a1]
    norm_num
  have hgood : (∀ b, ∃ z : ℤ, a1.ε 0 b = z) ∧ a1.ε 0 0 = 0 ∧ x 0 ≠ 0 ∧
      aNumerator F (0 : Fin 1) (a1.ε, x) ≠ 0 :=
    ⟨fun b => ⟨0, by simp [a1]⟩, by simp [a1], hx0, by rw [hN]; exact htwo⟩
  rw [genericAAssignment, aAssignmentOf_vertex, hs, aSeedAction_simple]
  have hsnd : (aSeedMutation F ((a1k : Fin 1)) (a1.ε, x)).2 = aMutation F (0 : Fin 1) (a1.ε, x) :=
    if_pos hgood
  change (aSeedMutation F ((a1k : Fin 1)) (a1.ε, x)).2 0 = _
  rw [hsnd, aMutation_self, hN]

/-- Transport of the generic A-coordinates of `a1` by `d1`: `A ∘ d1` is again an A-assignment,
and its value at the initial vertex is `2/X₀` (not `X₀`): it is the A-assignment with initial
value `2/X₀`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22; formula (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_transport_genericA :
    a1.IsAAssignment (a1.genericAAssignment ∘ (d1 : Equiv.Perm a1.Vertex)) ∧
    (a1.genericAAssignment ∘ (d1 : Equiv.Perm a1.Vertex)) (a1.vertex 1 0) =
      2 / algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
        (MvPolynomial.X 0) ∧
    a1.genericAAssignment ∘ (d1 : Equiv.Perm a1.Vertex) = a1.aAssignmentOf _
      (fun _ => 2 / algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
        (MvPolynomial.X 0)) := by
  have hv : (a1.genericAAssignment ∘ (d1 : Equiv.Perm a1.Vertex)) (a1.vertex 1 0) =
      2 / algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
        (MvPolynomial.X 0) := by
    rw [Function.comp_apply, apply_vertex, transportSimplex_d1.1]
    exact a1_genericA_g1
  refine ⟨a1.genericAAssignment_spec.1.1.comp_transport d1, hv, ?_⟩
  rw [genericAAssignment_comp_transport]
  congr 1
  funext j
  fin_cases j
  rw [← apply_vertex]
  exact hv

/-- The generic X-coordinate of `a1` at `s₀` is `X₀⁻¹`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_genericX_g1 :
    a1.genericXAssignment g1 0 =
      (algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
        (MvPolynomial.X 0))⁻¹ := by
  obtain ⟨h0, -, -, -, hadd, -⟩ := positiveCone_props (Fin 1)
  have hmem := a1.genericXAssignment_spec.2
  have hne : ∀ y ∈ positiveCone (Fin 1), y ≠ 0 := fun y hy h => h0 (h ▸ hy)
  have e := a1.xAssignmentOf_mul_simple _ (fun j => algebraMap (MvPolynomial (Fin 1) ℤ)
    (FractionRing (MvPolynomial (Fin 1) ℤ)) (MvPolynomial.X (R := ℤ) j)) 1 a1k
  rw [one_mul] at e
  change a1.genericXAssignment g1 = _ at e
  rw [e, xSeedMutation_snd]
  · simp [xMutation, a1k, xAssignmentOf_one]
  · refine ⟨fun b => a1.exchangeMatrixAt_integral 1 b _ fun h => a1k.2 h.2, ?_, ?_⟩
    · exact hne _ (hmem 1 0)
    · exact hne _ (hadd _ (hmem 1 0))

/-- Transport of the generic X-coordinates of `a1` by `d1`: an X-assignment with value `X₀⁻¹` at
the initial simplex, the X-assignment with these initial values.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22; formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_transport_genericX :
    a1.IsXAssignment (transportX d1 a1.genericXAssignment) ∧
    transportX d1 a1.genericXAssignment 1 0 =
      (algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
        (MvPolynomial.X 0))⁻¹ ∧
    transportX d1 a1.genericXAssignment =
      a1.xAssignmentOf _ (transportX d1 a1.genericXAssignment 1) := by
  refine ⟨a1.genericXAssignment_spec.1.1.transport d1, ?_, transportX_genericXAssignment d1⟩
  rw [transportX, transportSimplex_d1.1, decorationPerm_d1, Equiv.Perm.one_apply]
  exact a1_genericX_g1

/-- Every top simplex of `fp` is the initial one (`W` is trivial: no mutable index).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem fp_simplex_eq_one (w : fp.Simplex) : w = 1 := by
  have hnil : fp.normalForm w = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun m _ => m.2 trivial
  rw [← fp.wordProd_normalForm w, hnil, CoxeterSystem.wordProd_nil]

open scoped Classical in
/-- The swap of the two vertices of `S` for `fp`, as an element of `D` (by the converse
criterion: `τ = id`, `σ = (0 1)`, `ε = 0`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def dfp : fp.exchangeStabilizer :=
  ⟨Equiv.swap (fp.vertex 1 0) (fp.vertex 1 1), mem_exchangeStabilizer_of _ id (Equiv.swap 0 1)
    Function.surjective_id (fun w j => by
      rw [fp_simplex_eq_one w]
      fin_cases j
      · exact Equiv.swap_apply_left _ _
      · exact Equiv.swap_apply_right _ _)
    fun w a b => by
      rw [id, exchangeMatrixAt_eq_of_fixed fp (fun k => absurd trivial k.2)]
      rfl⟩

open scoped Classical in
/-- The swap relabels the decorations by the transposition `(0 1)`: a reading with `σ = 1`
fails; the simplex is kept.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem dfp_decoration : decorationPerm dfp = Equiv.swap 0 1 ∧ decorationPerm dfp ≠ 1 ∧
    transportSimplex dfp 1 = 1 := by
  have hv : ∀ j, (dfp : Equiv.Perm fp.Vertex) (fp.vertex 1 j) = fp.vertex 1 (Equiv.swap 0 1 j) :=
    fun j => by
      fin_cases j
      · exact Equiv.swap_apply_left _ _
      · exact Equiv.swap_apply_right _ _
  have hσ := decorationPerm_eq_of_apply dfp hv
  refine ⟨hσ, fun h => ?_, transportSimplex_eq_of_apply dfp fun j => ⟨_, hv j⟩⟩
  have e := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) (hσ.symm.trans h)
  simp at e

/-- The transported X-coordinates of `fp` read the other face: `transportX dfp X 1 0 = X 1 1`
(at `X w j = j + 1`: the value `2`, not `1`). Degenerate for the transport theorem: `fp` has no
mutable direction.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem transportX_dfp : transportX dfp (fun _ j => ((j : ℕ) : ℚ) + 1) 1 0 = 2 := by
  rw [transportX, dfp_decoration.1]
  norm_num

/-- The relabelling `(0 1)` of `dfp` lies in `Per` (degenerate: every index of `fp` is frozen).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem dfp_per : Equiv.swap (0 : Fin 2) 1 ∈ fp.per :=
  dfp_decoration.1 ▸ decorationPerm_mem_per dfp

/-- `A₂`: `ε = [[0,1],[-1,0]]`, nothing frozen.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a2 : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 1; -1, 0]
  ε_int i j _ := ⟨(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j, by
    fin_cases i <;> fin_cases j <;> simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The mutable index `i` of `a2`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a2k (i : Fin 2) : {k // k ∉ a2.frozen} := ⟨i, fun h => h⟩

/-- The generator `s_i` of `W` for `a2`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
abbrev g2 (i : Fin 2) : a2.Simplex := a2.mutationCoxeterMatrix.simple (a2k i)

/-- For `A₂` each mutation negates the exchange matrix, and negates it back.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (12), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a2_mutation (k : Fin 2) :
    matrixMutation k a2.ε = -a2.ε ∧ matrixMutation k (-a2.ε) = a2.ε := by
  refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [matrixMutation, a2]

/-- The exchange matrix of `a2` at `s₀` is `−ε`: `ε_{s₀}(0, 1) = −1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a2_exchangeMatrixAt_g0 : a2.exchangeMatrixAt (g2 0) 0 1 = -1 := by
  have hinv : (g2 0)⁻¹ = g2 0 := a2.mutationCoxeterMatrix.toCoxeterSystem.inv_simple _
  rw [exchangeMatrixAt, hinv, mutationAction_simple_eq, (a2_mutation _).1]
  simp [a2]

/-- The exchange matrix of `a2` at the initial simplex is `ε`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a2_exchangeMatrixAt_one : a2.exchangeMatrixAt 1 = a2.ε := by
  rw [exchangeMatrixAt, inv_one, map_one]
  rfl

/-- `s₁ s₀` (that is, `(s₀ s₁)⁻¹`) fixes the exchange matrix of `a2`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (12), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a2_rotation : a2.mutationAction (g2 0 * g2 1)⁻¹ a2.ε = a2.ε := by
  have hinv : ∀ i, (g2 i)⁻¹ = g2 i := fun i =>
    a2.mutationCoxeterMatrix.toCoxeterSystem.inv_simple _
  rw [mul_inv_rev, hinv, hinv, map_mul, Equiv.Perm.mul_apply, mutationAction_simple_eq,
    mutationAction_simple_eq, (a2_mutation _).1, (a2_mutation _).2]

/-- Left multiplication by `u` lies in `D` if `u⁻¹` fixes `ε` under the mutations.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem leftMul_mem_of {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) (u : s.Simplex)
    (h : s.mutationAction u⁻¹ s.ε = s.ε) : leftMul s u ∈ s.exchangeStabilizer :=
  mem_exchangeStabilizer_of (τ := (u * ·)) (σ := 1) _
    (fun w => ⟨u⁻¹ * w, mul_inv_cancel_left u w⟩) (fun _ _ => rfl)
    fun w a b => by
      simp only [exchangeMatrixAt, mul_inv_rev, map_mul, Equiv.Perm.mul_apply, h]
      rfl

/-- Left multiplication by `s₀ s₁` as an element of `D` for `a2` (the exchange matrix is not zero).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def d2 : a2.exchangeStabilizer :=
  ⟨leftMul a2 (g2 0 * g2 1), leftMul_mem_of a2 _ a2_rotation⟩

/-- The transport by `d2`: `transportSimplex d2 1 = s₀ s₁`, and `ε_{s₀ s₁}(0, 1) = ε(0, 1) = 1`
by the transport of `ε` (`σ = 1`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem d2_transport : transportSimplex d2 1 = g2 0 * g2 1 ∧ decorationPerm d2 = 1 ∧
    a2.exchangeMatrixAt (g2 0 * g2 1) 0 1 = 1 := by
  have hv : ∀ j, (d2 : Equiv.Perm a2.Vertex) (a2.vertex 1 j) =
      a2.vertex (g2 0 * g2 1) ((1 : Equiv.Perm (Fin 2)) j) := fun j => by
    change leftMul a2 _ (a2.vertex 1 j) = _
    rw [leftMul_vertex, mul_one]
    rfl
  have hT : transportSimplex d2 1 = g2 0 * g2 1 :=
    transportSimplex_eq_of_apply d2 fun j => ⟨_, hv j⟩
  have hσ : decorationPerm d2 = 1 := decorationPerm_eq_of_apply d2 hv
  refine ⟨hT, hσ, ?_⟩
  have e := exchangeMatrixAt_transport d2 1 0 1
  rw [hT, hσ, Equiv.Perm.one_apply, Equiv.Perm.one_apply, a2_exchangeMatrixAt_one] at e
  rw [e]
  simp [a2]

/-- Non-example: left multiplication by `s₀` is NOT in `D` for `a2`: it would carry `ε = ε_1` to
`ε_{s₀} = −ε` (read through `exchangeMatrixAt_transport`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem leftMul_g0_not_mem : leftMul a2 (g2 0) ∉ a2.exchangeStabilizer := by
  intro h
  set d : a2.exchangeStabilizer := ⟨leftMul a2 (g2 0), h⟩
  have hv : ∀ j, (d : Equiv.Perm a2.Vertex) (a2.vertex 1 j) =
      a2.vertex (g2 0) ((1 : Equiv.Perm (Fin 2)) j) := fun j => by
    change leftMul a2 _ (a2.vertex 1 j) = _
    rw [leftMul_vertex, mul_one]
    rfl
  have e := exchangeMatrixAt_transport d 1 0 1
  rw [transportSimplex_eq_of_apply d fun j => ⟨_, hv j⟩, decorationPerm_eq_of_apply d hv,
    Equiv.Perm.one_apply, Equiv.Perm.one_apply, a2_exchangeMatrixAt_g0,
    a2_exchangeMatrixAt_one] at e
  simp [a2] at e
  norm_num at e

/-- The generic A- and X-coordinates of `a2` transported by `d2` are again assignments.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a2_transport_generic :
    a2.IsAAssignment (a2.genericAAssignment ∘ (d2 : Equiv.Perm a2.Vertex)) ∧
    a2.IsXAssignment (transportX d2 a2.genericXAssignment) :=
  ⟨a2.genericAAssignment_spec.1.1.comp_transport d2,
    a2.genericXAssignment_spec.1.1.transport d2⟩

/-- In `Frac ℤ[X₀]`, `X₀⁻¹ ≠ X₀`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem inv_var_ne_var :
    (algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
      (MvPolynomial.X 0))⁻¹ ≠
    algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
      (MvPolynomial.X 0) := by
  set F := FractionRing (MvPolynomial (Fin 1) ℤ)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) F
  have hx0 : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (MvPolynomial.X_ne_zero 0)
  intro h
  have hxx : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) *
      algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) = 1 := by
    calc _ = algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) *
          (algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0))⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel₀ hx0
  have h1 : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0 * MvPolynomial.X 0) =
      algebraMap (MvPolynomial (Fin 1) ℤ) F 1 := by
    rw [map_mul, map_one]
    exact hxx
  have h3 := congrArg MvPolynomial.constantCoeff (hinj h1)
  simp at h3

/-- Non-example for `∆_X`, read pointwise: `d1 ∈ D` moves the generic X-coordinate at the
initial simplex (`X₀ ↦ X₀⁻¹`), so `d1 ∉ ∆_X`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem d1_not_mem_coordinateStabilizerX :
    (d1 : Equiv.Perm a1.Vertex) ∉ a1.coordinateStabilizerX := by
  rw [mem_coordinateStabilizerX_iff]
  rintro ⟨h, hX⟩
  have e := congrFun (congrFun hX 1) 0
  change transportX d1 a1.genericXAssignment 1 0 = _ at e
  rw [a1_transport_genericX.2.1, a1.genericXAssignment_spec.1.2 0] at e
  exact inv_var_ne_var e

/-- The relabelling `X₀ ↔ X₁` of `Frac ℤ[X₀, X₁]` carries `(X₀ + 1)/X₁` to `(X₁ + 1)/X₀`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem relabelField_swap :
    relabelField (Fin 2) (Equiv.swap 0 1)
      ((algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
        (MvPolynomial.X 0) + 1) /
        algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (MvPolynomial.X 1)) =
      (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
        (MvPolynomial.X 1) + 1) /
        algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (MvPolynomial.X 0) := by
  rw [map_div₀, map_add, map_one, relabelField_X, relabelField_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right]

/-- A field map (the relabelling `X₀ ↔ X₁`) carries the generic A- and X-coordinates of `a3` to
A- and X-assignments with initial values `X₁, X₀, X₂`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22; formulas (13), (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a3_relabel_generic :
    a3.IsAAssignment ((relabelField (Fin 3) (Equiv.swap 0 1)).toRingHom ∘
      a3.genericAAssignment) ∧
    a3.IsXAssignment (fun w a => (relabelField (Fin 3) (Equiv.swap 0 1)).toRingHom
      (a3.genericXAssignment w a)) ∧
    relabelField (Fin 3) (Equiv.swap 0 1) (a3.genericAAssignment (a3.vertex 1 0)) =
      algebraMap (MvPolynomial (Fin 3) ℤ) _ (MvPolynomial.X 1) := by
  refine ⟨a3.genericAAssignment_spec.1.1.map _, a3.genericXAssignment_spec.1.1.map _, ?_⟩
  rw [a3.genericAAssignment_spec.1.2 0, relabelField_X, Equiv.swap_apply_left]

open scoped Classical in
/-- For `fp` every `d ∈ D` fixes the (only) simplex, and its specialisation is the relabelling
of the variables by `σ_d`: `A ∘ d = ψ ∘ A` and `X ∘ d = ψ ∘ X`. Hence `∆_A`, `∆_X`, `∆` are
normal in `D` for `fp` (degenerate: `fp` has no mutable direction).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Definition 2.14 and the sentence after it, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem fp_normal : (fp.coordinateStabilizer.subgroupOf fp.exchangeStabilizer).Normal := by
  have hT : ∀ d : fp.exchangeStabilizer, transportSimplex d 1 = 1 := fun d => fp_simplex_eq_one _
  refine normal_coordinateStabilizer_of
    (fun d => ⟨(relabelField (Fin 2) (decorationPerm d)).toRingHom,
      genericAAssignment_comp_transport_eq_map d _ fun j => ?_⟩)
    (fun d => ⟨(relabelField (Fin 2) (decorationPerm d)).toRingHom,
      transportX_genericXAssignment_eq_map d _ fun j => ?_⟩)
  · change relabelField (Fin 2) (decorationPerm d) (algebraMap _ _ (MvPolynomial.X j)) = _
    rw [relabelField_X, hT, fp.genericAAssignment_spec.1.2]
  · change relabelField (Fin 2) (decorationPerm d) (algebraMap _ _ (MvPolynomial.X j)) = _
    rw [relabelField_X, hT, fp.genericXAssignment_spec.1.2]

/-- One mutation step at a concrete instance: in `Frac ℤ[X₀, X₁]` the pair `X₀' = (X₁ + 1)/X₀`,
`X₁` is algebraically independent (the substitution `X₀ ↦ (X₁ + 1)/X₀` is injective).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem injective_step_example :
    Function.Injective (MvPolynomial.aeval (R := ℤ) (Function.update
      (fun j => algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
        (MvPolynomial.X j)) 0
      (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (MvPolynomial.X 1 + 1) /
        algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (MvPolynomial.X 0)))) := by
  refine injective_aeval_update_div (fun h => ?_) ⟨MvPolynomial.X ⟨1, by decide⟩ + 1, ?_⟩
  · have := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h
    simp at this
  · simp

/-- For `A₁` the specialisation of `d1` sends `X₀` to `2/X₀` (the generic A-coordinate at the
other simplex), and the generic cluster `{2/X₀}` at `s₀` is algebraically independent.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Definition 2.14 and the proof of Lemma 2.15, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_specialisation :
    (∃ ψ : FractionRing (MvPolynomial (Fin 1) ℤ) →+* FractionRing (MvPolynomial (Fin 1) ℤ),
      ψ (algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
        (MvPolynomial.X 0)) =
        2 / algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
          (MvPolynomial.X 0)) ∧
    Function.Injective (MvPolynomial.aeval (R := ℤ) fun j =>
      a1.genericAAssignment (a1.vertex g1 j)) := by
  refine ⟨?_, a1.injective_aeval_genericA g1⟩
  obtain ⟨ψ, hψ⟩ := a1.exists_specialisationA d1
  refine ⟨ψ, ?_⟩
  rw [hψ 0, transportSimplex_d1.1, decorationPerm_d1, Equiv.Perm.one_apply]
  exact a1_genericA_g1

/-- In `Frac ℤ[X₀]`, `2/X₀ ≠ X₀`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem two_div_var_ne_var :
    2 / algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
      (MvPolynomial.X 0) ≠
    algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
      (MvPolynomial.X 0) := by
  set F := FractionRing (MvPolynomial (Fin 1) ℤ)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) F
  have hx0 : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (MvPolynomial.X_ne_zero 0)
  intro h
  rw [div_eq_iff hx0] at h
  have h2 : algebraMap (MvPolynomial (Fin 1) ℤ) F 2 =
      algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0 * MvPolynomial.X 0) := by
    rw [map_mul, map_ofNat]
    exact h
  have h3 := congrArg MvPolynomial.constantCoeff (hinj h2)
  simp only [map_mul, MvPolynomial.constantCoeff_X, mul_zero] at h3
  rw [map_ofNat] at h3
  norm_num at h3

/-- For `A₁`, `A ∘ d1 = ψ ∘ A` for a field map `ψ` (the specialisation `X₀ ↦ 2/X₀`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Definition 2.14 and the proof of Lemma 2.15, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_transport_eq_map :
    ∃ ψ : FractionRing (MvPolynomial (Fin 1) ℤ) →+* FractionRing (MvPolynomial (Fin 1) ℤ),
      a1.genericAAssignment ∘ (d1 : Equiv.Perm a1.Vertex) = ψ ∘ a1.genericAAssignment :=
  let ⟨ψ, hψ⟩ := a1.exists_specialisationA d1
  ⟨ψ, genericAAssignment_comp_transport_eq_map d1 ψ hψ⟩

/-- `∆_A ⊴ D` for `A₁`, directly from the specialisation of every element of `D`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Definition 2.14 and the sentence after it, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_normal_of : (a1.coordinateStabilizerA.subgroupOf a1.exchangeStabilizer).Normal :=
  normal_coordinateStabilizerA_of fun d =>
    let ⟨ψ, hψ⟩ := a1.exists_specialisationA d
    ⟨ψ, genericAAssignment_comp_transport_eq_map d ψ hψ⟩

/-- `∆_A ⊴ D` for `A₁` (by the module's `normal_coordinateStabilizerA`), as an instance of this
file's namespace.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Definition 2.14 and the sentence after it, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
instance a1_normalA : (a1.coordinateStabilizerA.subgroupOf a1.exchangeStabilizer).Normal :=
  a1.normal_coordinateStabilizerA

/-- `Γ_A = D/∆_A` is a group for `A₁`; the class of `d1` in it is not the unit (`d1 ∉ ∆_A`: it
moves `X₀` to `2/X₀`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Definition 2.14, the sentence after it, Lemma 2.15 and 'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_modularQuotientA_ne_one :
    (QuotientGroup.mk d1 : a1.ModularQuotient a1.coordinateStabilizerA) ≠ 1 := by
  intro h
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, mem_coordinateStabilizerA_iff] at h
  have e := h.2 (a1.vertex 1 0)
  rw [a1.genericAAssignment_spec.1.2 0] at e
  have e' := (a1_transport_genericA.2.1).symm.trans e
  exact two_div_var_ne_var e'

end ClusterEnsemble.TransportSanity
