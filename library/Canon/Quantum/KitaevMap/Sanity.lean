import Canon.Quantum.KitaevMap
import Canon.Quantum.KitaevModel
import Canon.LevinWen.ZModTwo
import Canon.CombinatorialMap.SquareTorus
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.Quantum.KitaevMap
import Canon.Lemmas.Quantum.KitaevModel
import Canon.Lemmas.Quantum.KitaevSphere
import Canon.Lemmas.Quantum.PauliString

/-!
# Tests for the quantum double model on a cell decomposition

* the gauge transformations act on edges leaving, entering and looping at a vertex as the source
  says, and form an action;
* the holonomy does not care where the walk around the face starts, and gauge transformations
  conjugate it, so the terms are commuting orthogonal projections;
* the Hamiltonian is the sum of the `1 - A_v` and the `1 - B_f` up to a constant, and its ground
  states are the vectors that all terms fix; applying all `A_v` to the vacuum gives one;
* on the square lattice, with its edges run to the east and to the north, `A_v` and `B_f` are the
  star and plaquette operators of the source, made of the operators `L` and `T` of four edges;
* for the group of order two the terms are `(1 + A) / 2` and `(1 + B) / 2` for the products of
  Pauli operators of the toric code on the same map;
* on the boundary of the tetrahedron the model is the one of the triangulation;
* values for the permutations of three letters on small maps.
-/

namespace CombinatorialMapB

namespace KitaevMapTest

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)
  (o : {dir : E → D // ∀ e, M.edge (dir e) = e}) {G : Type*} [Group G]

section Gauge

variable [DecidableEq V]

/-- An edge pointing away from `v` is multiplied by `g` on the left. -/
theorem gaugeTransform_of_tail (v : V) (g : G) (x : E → G) (e : E) (h : M.vert (o.1 e) = v)
    (h' : M.vert (M.flip (o.1 e)) ≠ v) : M.gaugeTransform o v g x e = g * x e := by
  simp [gaugeTransform, h, h']

/-- An edge pointing towards `v` is multiplied by `g⁻¹` on the right. -/
theorem gaugeTransform_of_head (v : V) (g : G) (x : E → G) (e : E) (h : M.vert (o.1 e) ≠ v)
    (h' : M.vert (M.flip (o.1 e)) = v) : M.gaugeTransform o v g x e = x e * g⁻¹ := by
  simp [gaugeTransform, h, h']

/-- A loop at `v` is conjugated. -/
theorem gaugeTransform_of_loop (v : V) (g : G) (x : E → G) (e : E) (h : M.vert (o.1 e) = v)
    (h' : M.vert (M.flip (o.1 e)) = v) : M.gaugeTransform o v g x e = g * x e * g⁻¹ := by
  simp [gaugeTransform, h, h']

/-- The other edges are left alone. -/
theorem gaugeTransform_of_ne (v : V) (g : G) (x : E → G) (e : E) (h : M.vert (o.1 e) ≠ v)
    (h' : M.vert (M.flip (o.1 e)) ≠ v) : M.gaugeTransform o v g x e = x e := by
  simp [gaugeTransform, h, h']

/-- The identity acts trivially. -/
theorem gaugeTransform_one (v : V) (x : E → G) : M.gaugeTransform o v 1 x = x := by
  funext e; simp [gaugeTransform]

/-- The transformations at one vertex compose as the group elements. -/
theorem gaugeTransform_mul (v : V) (g h : G) (x : E → G) :
    M.gaugeTransform o v g (M.gaugeTransform o v h x) = M.gaugeTransform o v (g * h) x := by
  funext e
  by_cases h1 : M.vert (o.1 e) = v <;> by_cases h2 : M.vert (M.flip (o.1 e)) = v <;>
    simp [gaugeTransform, h1, h2, mul_assoc]

/-- The transformations at two vertices commute. -/
theorem gaugeTransform_comm {v w : V} (hvw : v ≠ w) (g h : G) (x : E → G) :
    M.gaugeTransform o v g (M.gaugeTransform o w h x) =
      M.gaugeTransform o w h (M.gaugeTransform o v g x) := by
  funext e
  by_cases h1 : M.vert (o.1 e) = v <;> by_cases h2 : M.vert (M.flip (o.1 e)) = v <;>
    by_cases h3 : M.vert (o.1 e) = w <;> by_cases h4 : M.vert (M.flip (o.1 e)) = w <;>
      simp_all [gaugeTransform, mul_assoc]

end Gauge

section Holonomy

variable [DecidableEq D]

/-- The two darts of an edge read inverse elements. -/
theorem dartValue_flip (x : E → G) (d : D) :
    M.dartValue o x (M.flip d) = (M.dartValue o x d)⁻¹ := by
  have he : M.edge (M.flip d) = M.edge d := ((M.edge_eq_iff d _).2 (Or.inr rfl)).symm
  rcases (M.edge_eq_iff d (o.1 (M.edge d))).1 (o.2 (M.edge d)).symm with h | h
  · simp [dartValue, he, h, (M.flip_ne d).symm]
  · simp [dartValue, he, h, M.flip_ne d]

/-- A gauge transformation at `v` multiplies the value of a dart by `g` on the left if it starts at
`v` and by `g⁻¹` on the right if it ends at `v`. -/
theorem dartValue_gaugeTransform [DecidableEq V] (v : V) (g : G) (x : E → G) (d : D) :
    M.dartValue o (M.gaugeTransform o v g x) d =
      (if M.vert d = v then g else 1) * M.dartValue o x d *
        (if M.vert (M.flip d) = v then g⁻¹ else 1) := by
  rcases (M.edge_eq_iff d (o.1 (M.edge d))).1 (o.2 (M.edge d)).symm with h | h
  · simp [dartValue, gaugeTransform, h]
  · simp only [dartValue, gaugeTransform, h, if_neg (M.flip_ne d), M.flip_flip]
    split_ifs <;> simp [mul_assoc]

/-- A gauge transformation conjugates the holonomy: it is trivial before iff it is after. -/
theorem faceHolonomy_gaugeTransform [DecidableEq V] (v : V) (g : G) (x : E → G) (d : D) :
    M.faceHolonomy o (M.gaugeTransform o v g x) d =
      (if M.vert d = v then g else 1) * M.faceHolonomy o x d *
        (if M.vert d = v then g else 1)⁻¹ := by
  have key : ∀ m : ℕ, ((List.range m).map fun k =>
      M.dartValue o (M.gaugeTransform o v g x) (((M.rot⁻¹ * M.flip) ^ k) d)).prod =
      (if M.vert d = v then g else 1) * ((List.range m).map fun k =>
        M.dartValue o x (((M.rot⁻¹ * M.flip) ^ k) d)).prod *
        (if M.vert (((M.rot⁻¹ * M.flip) ^ m) d) = v then g else 1)⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hnext : M.vert (((M.rot⁻¹ * M.flip) ^ (m + 1)) d) =
          M.vert (M.flip (((M.rot⁻¹ * M.flip) ^ m) d)) := by
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, eq_comm, M.vert_eq_iff]
        exact ⟨-1, by simp⟩
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one]
      rw [ih, hnext, dartValue_gaugeTransform]
      split_ifs <;> simp [mul_assoc]
  have hp : ((M.rot⁻¹ * M.flip) ^ Function.minimalPeriod (M.rot⁻¹ * M.flip) d) d = d := by
    rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_minimalPeriod]
  have := key (Function.minimalPeriod (M.rot⁻¹ * M.flip) d)
  rw [hp] at this
  exact this

/-- Starting one dart later conjugates the holonomy by the first value. -/
theorem faceHolonomy_next (x : E → G) (d : D) :
    M.faceHolonomy o x ((M.rot⁻¹ * M.flip) d) =
      (M.dartValue o x d)⁻¹ * M.faceHolonomy o x d * M.dartValue o x d := by
  set φ := M.rot⁻¹ * M.flip with hφ
  have hmem := φ.injective.mem_periodicPts d
  have hp : Function.minimalPeriod φ (φ d) = Function.minimalPeriod φ d :=
    Function.minimalPeriod_apply hmem
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Function.minimalPeriod_pos_of_mem_periodicPts hmem).ne'
  have hback : (φ ^ m) (φ d) = d := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, ← Equiv.Perm.iterate_eq_pow, ← Nat.succ_eq_add_one,
      ← hm, Function.iterate_minimalPeriod]
  simp only [faceHolonomy, ← hφ, hp, hm]
  rw [List.range_succ_eq_map]
  conv_lhs => rw [← List.range_succ_eq_map, List.range_succ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, List.map_map, Function.comp_def, hback, pow_zero,
    Equiv.Perm.one_apply, inv_mul_cancel_left]
  rfl

/-- So it is trivial from every start as soon as it is from one. -/
theorem forall_faceHolonomy_eq_one_iff (x : E → G) (d : D) :
    (∀ d', M.face d' = M.face d → M.faceHolonomy o x d' = 1) ↔ M.faceHolonomy o x d = 1 := by
  refine ⟨fun h => h d rfl, fun h d' hd' => ?_⟩
  obtain ⟨n, rfl⟩ := ((M.face_eq_iff d d').1 hd'.symm).exists_nat_pow_eq
  clear hd'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, faceHolonomy_next, ih]
    simp

/-- Reversing the orientation of the edges and inverting the labels changes no holonomy. -/
theorem dartValue_reverse (x : E → G) (d : D) :
    M.dartValue ⟨fun e => M.flip (o.1 e),
        fun e => ((M.edge_eq_iff _ _).2 (Or.inr rfl)).symm.trans (o.2 e)⟩ (fun e => (x e)⁻¹) d =
      M.dartValue o x d := by
  rcases (M.edge_eq_iff d (o.1 (M.edge d))).1 (o.2 (M.edge d)).symm with h | h
  · simp [dartValue, h, M.flip_ne d]
  · simp [dartValue, h, M.flip_flip, M.flip_ne d]

end Holonomy

section Operators

variable [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [DecidableEq V]

/-- The value of `A_v ψ` is the average of `ψ` over the orbit. -/
theorem vertexTerm_apply (v : V) (ψ : EuclideanSpace ℂ (E → G)) (y : E → G) :
    (M.quantumDoubleVertexTerm o G v ψ).ofLp y =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ψ.ofLp (M.gaugeTransform o v g y) := by
  simp only [quantumDoubleVertexTerm, smul_apply, sum_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Matrix.of_apply, ite_mul, one_mul, zero_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  rw [Finset.sum_eq_single (M.gaugeTransform o v g⁻¹ y)]
  · simp [gaugeTransform_mul, gaugeTransform_one]
  · intro z _ hz
    rw [if_neg]
    intro hy
    exact hz (by rw [hy, gaugeTransform_mul, inv_mul_cancel, gaugeTransform_one])
  · simp

/-- `A_v` is idempotent. -/
theorem vertexTerm_mul_self (v : V) :
    M.quantumDoubleVertexTerm o G v * M.quantumDoubleVertexTerm o G v =
      M.quantumDoubleVertexTerm o G v := by
  ext ψ y
  simp only [mul_apply_eq_comp, vertexTerm_apply, gaugeTransform_mul]
  have hsum : ∀ g : G, ∑ k : G, ψ.ofLp (M.gaugeTransform o v (k * g) y) =
      ∑ m : G, ψ.ofLp (M.gaugeTransform o v m y) :=
    fun g => Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => rfl
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `A_v` is self-adjoint. -/
theorem isSelfAdjoint_vertexTerm (v : V) : IsSelfAdjoint (M.quantumDoubleVertexTerm o G v) := by
  rw [isSelfAdjoint_iff, quantumDoubleVertexTerm, ← map_sum, ← map_smul, ← map_star]
  congr 1
  ext x y
  simp only [Matrix.star_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
    star_mul', star_sum, apply_ite (Star.star : ℂ → ℂ), star_one, star_zero, star_inv₀,
    star_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => if_congr ?_ rfl rfl
  exact ⟨fun h => by rw [h, Equiv.inv_apply, gaugeTransform_mul, inv_mul_cancel,
      gaugeTransform_one],
    fun h => by rw [h, Equiv.inv_apply, gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]⟩

variable [DecidableEq D]

open Classical in
omit [DecidableEq V] in
/-- `B_f` fixes the labellings with trivial holonomy and kills the others. -/
theorem faceTerm_apply (f : F) (ψ : EuclideanSpace ℂ (E → G)) (x : E → G) :
    (M.quantumDoubleFaceTerm o G f ψ).ofLp x =
      (if ∀ d, M.face d = f → M.faceHolonomy o x d = 1 then 1 else 0) * ψ.ofLp x := by
  simp only [quantumDoubleFaceTerm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

omit [DecidableEq V] in
/-- `B_f` is idempotent. -/
theorem faceTerm_mul_self (f : F) :
    M.quantumDoubleFaceTerm o G f * M.quantumDoubleFaceTerm o G f =
      M.quantumDoubleFaceTerm o G f := by
  ext ψ x
  simp only [mul_apply_eq_comp, faceTerm_apply]
  split_ifs <;> simp

omit [DecidableEq V] in
/-- `B_f` is self-adjoint. -/
theorem isSelfAdjoint_faceTerm (f : F) : IsSelfAdjoint (M.quantumDoubleFaceTerm o G f) := by
  rw [isSelfAdjoint_iff, quantumDoubleFaceTerm, ← map_star]
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- A vertex term commutes with every face term. -/
theorem commute_vertexTerm_faceTerm (v : V) (f : F) :
    Commute (M.quantumDoubleVertexTerm o G v) (M.quantumDoubleFaceTerm o G f) := by
  classical
  have hiff : ∀ (g : G) (x : E → G),
      (∀ d, M.face d = f → M.faceHolonomy o (M.gaugeTransform o v g x) d = 1) ↔
        ∀ d, M.face d = f → M.faceHolonomy o x d = 1 := fun g x =>
    forall_congr' fun d => imp_congr_right fun _ => by
      rw [faceHolonomy_gaugeTransform, conj_eq_one_iff]
  ext ψ x
  simp only [mul_apply_eq_comp, vertexTerm_apply, faceTerm_apply, hiff,
    ← Finset.mul_sum]
  ring

/-- The Hamiltonian is Hermitian. -/
theorem isSelfAdjoint_hamiltonian [Fintype V] [Fintype F] :
    IsSelfAdjoint (M.quantumDoubleHamiltonian o G) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', quantumDoubleHamiltonian, map_sub, map_neg, map_sum,
    map_sum]
  simp only [fun v => ContinuousLinearMap.isSelfAdjoint_iff'.1
      (isSelfAdjoint_vertexTerm (G := G) M o v),
    fun f => ContinuousLinearMap.isSelfAdjoint_iff'.1 (isSelfAdjoint_faceTerm (G := G) M o f)]

omit [DecidableEq D] in
/-- The vertex terms commute. -/
theorem commute_vertexTerm (v w : V) :
    Commute (M.quantumDoubleVertexTerm o G v) (M.quantumDoubleVertexTerm o G w) :=
  M.commute_quantumDoubleVertexTerm o v w

omit [DecidableEq V] in
/-- The face terms commute. -/
theorem commute_faceTerm (f f' : F) :
    Commute (M.quantumDoubleFaceTerm o G f) (M.quantumDoubleFaceTerm o G f') := by
  ext ψ x
  simp only [mul_apply_eq_comp, faceTerm_apply]
  ring

/-- The Hamiltonian of the source, the sum of the `1 - A_v` and the `1 - B_f`, is `H` up to the
number of vertices and faces. -/
theorem hamiltonian_add_card [Fintype V] [Fintype F] :
    M.quantumDoubleHamiltonian o G + (Fintype.card V + Fintype.card F) • 1 =
      ∑ v, (1 - M.quantumDoubleVertexTerm o G v) + ∑ f, (1 - M.quantumDoubleFaceTerm o G f) := by
  rw [quantumDoubleHamiltonian, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Finset.card_univ, add_nsmul]
  abel

/-- The ground states are the vectors that all vertex terms and all face terms fix. -/
theorem mem_groundSpace_iff [Fintype V] [Fintype F] (ψ : EuclideanSpace ℂ (E → G)) :
    ψ ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G) ↔
      (∀ v, M.quantumDoubleVertexTerm o G v ψ = ψ) ∧ ∀ f, M.quantumDoubleFaceTerm o G f ψ = ψ :=
  M.mem_groundSpace_quantumDouble_iff_fixed o ψ

omit [DecidableEq V] in
/-- The vacuum, all of whose labels are the identity, is fixed by the face terms. -/
theorem faceTerm_vacuum (f : F) :
    M.quantumDoubleFaceTerm o G f (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
  classical
  have h (d : D) : M.faceHolonomy o (1 : E → G) d = 1 :=
    List.prod_eq_one fun y hy => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
      simp [dartValue]
  ext x
  rw [faceTerm_apply]
  by_cases hx : x = 1
  · simp [hx, h]
  · simp [hx]

/-- The projection of the vacuum by all vertex terms is a ground state. -/
theorem noncommProd_vertexTerm_vacuum [Fintype V] [Fintype F] :
    Finset.univ.noncommProd (M.quantumDoubleVertexTerm o G)
        (fun v _ w _ _ => commute_vertexTerm M o v w) (EuclideanSpace.single 1 1) ∈
      Quantum.groundSpace (M.quantumDoubleHamiltonian o G) ∧
    Finset.univ.noncommProd (M.quantumDoubleVertexTerm o G)
        (fun v _ w _ _ => commute_vertexTerm M o v w) (EuclideanSpace.single 1 1) ≠ 0 := by
  set P := Finset.univ.noncommProd (M.quantumDoubleVertexTerm o G)
    (fun v _ w _ _ => commute_vertexTerm M o v w) with hP
  refine ⟨(mem_groundSpace_iff M o _).2 ⟨fun v => ?_, fun f => ?_⟩, fun h => ?_⟩
  · have h1 : M.quantumDoubleVertexTerm o G v * P = P := by
      have h2 := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ v)
        (M.quantumDoubleVertexTerm o G) fun v _ w _ _ => commute_vertexTerm M o v w
      rw [hP, ← h2, ← mul_assoc, vertexTerm_mul_self]
    exact congrArg (fun T => T (EuclideanSpace.single 1 1)) h1
  · have h1 : Commute (M.quantumDoubleFaceTerm o G f) P :=
      Finset.noncommProd_commute _ _ _ _ fun v _ => (commute_vertexTerm_faceTerm M o v f).symm
    refine (congrArg (fun T => T (EuclideanSpace.single 1 1)) h1.eq).trans ?_
    exact congrArg P (faceTerm_vacuum M o f)
  · have hsum : ∀ ψ : EuclideanSpace ℂ (E → G), ∑ x, (P ψ).ofLp x = ∑ x, ψ.ofLp x := by
      refine Finset.noncommProd_induction _ _ _
        (fun T : EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G) =>
          ∀ ψ, ∑ x, (T ψ).ofLp x = ∑ x, ψ.ofLp x)
        (fun S T hS hT ψ => (hS _).trans (hT ψ)) (fun ψ => rfl) fun v _ ψ => ?_
      simp only [vertexTerm_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hg (g : G) : ∑ x, ψ.ofLp (M.gaugeTransform o v g x) = ∑ x, ψ.ofLp x :=
        Function.Bijective.sum_comp (Function.bijective_iff_has_inverse.2
          ⟨M.gaugeTransform o v g⁻¹, fun x => by simp [gaugeTransform_mul, gaugeTransform_one],
            fun x => by simp [gaugeTransform_mul, gaugeTransform_one]⟩) _
      simp [hg]
    simpa [h] using hsum (EuclideanSpace.single 1 1)

end Operators

section OrderTwo

open Multiplicative

variable [Fintype D] [Fintype E] [DecidableEq E] [DecidableEq D]

omit [Fintype E] [DecidableEq D] in
/-- The star counts the two ends of an edge. -/
theorem star_apply [DecidableEq V] (v : V) (e : E) :
    M.star v e = (if M.vert (o.1 e) = v then 1 else 0) +
      if M.vert (M.flip (o.1 e)) = v then 1 else 0 := by
  classical
  have h : (Finset.univ.filter fun d => M.vert d = v ∧ M.edge d = e) =
      ({o.1 e, M.flip (o.1 e)} : Finset D).filter fun d => M.vert d = v := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hv, rfl⟩
      exact ⟨(M.edge_eq_iff (o.1 _) d).1 (o.2 _), hv⟩
    · rintro ⟨hd | hd, hv⟩
      · exact ⟨hv, by rw [hd, o.2]⟩
      · exact ⟨hv, by rw [hd, ← (M.edge_eq_iff (o.1 e) _).2 (Or.inr rfl), o.2]⟩
  rw [CombinatorialMapB.star, h, Finset.card_filter, Finset.sum_pair (M.flip_ne _).symm]
  push_cast
  rfl

omit [DecidableEq D] in
/-- For the group of order two `A_v` is `(1 + X) / 2`, with `X` the product of the `σˣ` over the
star of `v`. -/
theorem vertexTerm_zmod_two [DecidableEq V] (v : V)
    (ψ : EuclideanSpace ℂ (E → Multiplicative (ZMod 2))) (y : E → ZMod 2) :
    (M.quantumDoubleVertexTerm o (Multiplicative (ZMod 2)) v ψ).ofLp (fun e => ofAdd (y e)) =
      (((1 / 2 : ℂ) • (1 + Quantum.pauliXString (M.star v)))
        (WithLp.toLp 2 fun z : E → ZMod 2 => ψ.ofLp fun e => ofAdd (z e))).ofLp y := by
  have h0 : M.gaugeTransform o v (ofAdd (0 : ZMod 2)) (fun e => ofAdd (y e)) =
      fun e => ofAdd (y e) := by rw [ofAdd_zero, gaugeTransform_one]
  have h1 : M.gaugeTransform o v (ofAdd (1 : ZMod 2)) (fun e => ofAdd (y e)) =
      fun e => ofAdd ((y + M.star v) e) := by
    funext e
    rw [Pi.add_apply, star_apply M o v e, gaugeTransform]
    generalize y e = a
    split_ifs <;> revert a <;> decide
  have hsum : ∀ φ : Multiplicative (ZMod 2) → ℂ, ∑ g, φ g = φ (ofAdd 0) + φ (ofAdd 1) := by
    intro φ
    rw [← Equiv.sum_comp Multiplicative.ofAdd φ]
    exact Fin.sum_univ_two _
  rw [vertexTerm_apply, hsum, h0, h1, Fintype.card_multiplicative, ZMod.card]
  simp [Quantum.pauliXString_apply, mul_add]

/-- For the group of order two `B_f` is `(1 + Z) / 2`, with `Z` the product of the `σᶻ` over the
boundary of `f`. -/
theorem faceTerm_zmod_two [DecidableEq V] [DecidableEq F] (f : F)
    (ψ : EuclideanSpace ℂ (E → Multiplicative (ZMod 2))) (y : E → ZMod 2) :
    (M.quantumDoubleFaceTerm o (Multiplicative (ZMod 2)) f ψ).ofLp (fun e => ofAdd (y e)) =
      (((1 / 2 : ℂ) • (1 + Quantum.pauliZString (M.dual.star f)))
        (WithLp.toLp 2 fun z : E → ZMod 2 => ψ.ofLp fun e => ofAdd (z e))).ofLp y := by
  classical
  obtain ⟨d, rfl⟩ := M.face_surjective f
  have hv : ∀ d', M.dartValue o (fun e => ofAdd (y e)) d' = ofAdd (y (M.edge d')) := by
    intro d'
    simp only [dartValue]
    split_ifs
    · rfl
    · rw [← ofAdd_neg, ZMod.neg_eq_self_mod_two]
  have hbij : ∑ k ∈ Finset.range (Function.minimalPeriod (M.rot⁻¹ * M.flip) d),
      y (M.edge (((M.rot⁻¹ * M.flip) ^ k) d)) =
      ∑ d' ∈ Finset.univ.filter (fun d' => M.face d' = M.face d), y (M.edge d') := by
    refine Finset.sum_bij (fun k _ => ((M.rot⁻¹ * M.flip) ^ k) d) (fun k _ => ?_) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((M.face_eq_iff d _).2 ⟨k, by simp⟩).symm
    · intro a ha b hb hab
      simp only [← Equiv.Perm.iterate_eq_pow] at hab
      exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
        hab
    · intro d' hd'
      obtain ⟨n, rfl⟩ := ((M.face_eq_iff d d').1 (Finset.mem_filter.1 hd').2.symm).exists_nat_pow_eq
      refine ⟨n % Function.minimalPeriod (M.rot⁻¹ * M.flip) d, Finset.mem_range.2 (Nat.mod_lt _
        (Function.minimalPeriod_pos_of_mem_periodicPts
          ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d))), ?_⟩
      rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow,
        Function.iterate_mod_minimalPeriod_eq]
    · intros; rfl
  have hdot : M.dual.star (M.face d) ⬝ᵥ y =
      ∑ d' ∈ Finset.univ.filter (fun d' => M.face d' = M.face d), y (M.edge d') := by
    rw [← Finset.sum_fiberwise (Finset.univ.filter fun d' => M.face d' = M.face d) M.edge]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_congr rfl fun d' hd' => by rw [(Finset.mem_filter.1 hd').2], Finset.sum_const,
      Finset.filter_filter, nsmul_eq_mul]
    rfl
  have hhol : M.faceHolonomy o (fun e => ofAdd (y e)) d = ofAdd (M.dual.star (M.face d) ⬝ᵥ y) := by
    rw [hdot, ← hbij, faceHolonomy, List.map_congr_left (fun k _ => hv _), ofAdd_sum]
    rfl
  have hiff : (∀ d', M.face d' = M.face d → M.faceHolonomy o (fun e => ofAdd (y e)) d' = 1) ↔
      M.dual.star (M.face d) ⬝ᵥ y = 0 := by
    rw [forall_faceHolonomy_eq_one_iff, hhol, ofAdd_eq_one]
  rw [faceTerm_apply]
  simp only [smul_apply, add_apply, PiLp.smul_apply, one_apply_eq_self,
    WithLp.ofLp_add, Pi.add_apply, Quantum.pauliZString_apply, smul_eq_mul, hiff]
  by_cases h0 : M.dual.star (M.face d) ⬝ᵥ y = 0
  · simp [h0, mul_add]
    ring
  · simp [h0]

end OrderTwo

section SquareLattice

variable {E G : Type*} [Fintype E] [DecidableEq E] [Group G] [Fintype G]

/-- The operator `L₊^g` of the source on the edge `e`: it sends `|z⟩` to `|g z⟩`. -/
noncomputable def mulLeftAt (e : E) (g : G) :
    EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.mulLeft (Pi.mulSingle e g : E → G))).toContinuousLinearEquiv

/-- The operator `L₋^g` of the source on the edge `e`: it sends `|z⟩` to `|z g⁻¹⟩`. -/
noncomputable def mulRightAt (e : E) (g : G) :
    EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.mulRight (Pi.mulSingle e g⁻¹ : E → G))).toContinuousLinearEquiv

/-- The value of `L₊^g ψ` at a labelling. -/
theorem mulLeftAt_apply (e : E) (g : G) (ψ : EuclideanSpace ℂ (E → G)) (x : E → G) :
    (mulLeftAt e g ψ).ofLp x = ψ.ofLp (Pi.mulSingle e g⁻¹ * x) := by
  rw [Pi.mulSingle_inv]
  rfl

/-- The value of `L₋^g ψ` at a labelling. -/
theorem mulRightAt_apply (e : E) (g : G) (ψ : EuclideanSpace ℂ (E → G)) (x : E → G) :
    (mulRightAt e g ψ).ofLp x = ψ.ofLp (x * Pi.mulSingle e g) := by
  have : (mulRightAt e g ψ).ofLp x = ψ.ofLp (x * (Pi.mulSingle e g⁻¹)⁻¹) := rfl
  rw [this, ← Pi.mulSingle_inv, inv_inv]

variable [DecidableEq G]

/-- The operator `T₊^h` of the source on the edge `e`, the projection onto `|h⟩`; `T₋^h` is
`T₊^(h⁻¹)`. -/
noncomputable def labelAt (e : E) (h : G) :
    EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x : E → G => if x e = h then 1 else 0)

omit [Group G] in
/-- The value of `T₊^h ψ` at a labelling. -/
theorem labelAt_apply (e : E) (h : G) (ψ : EuclideanSpace ℂ (E → G)) (x : E → G) :
    (labelAt e h ψ).ofLp x = (if x e = h then 1 else 0) * ψ.ofLp x := by
  simp [labelAt, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- The operator `L₊^g` on the basis: it multiplies the label of the edge by `g` on the left. -/
theorem mulLeftAt_single (e : E) (g : G) (x : E → G) :
    mulLeftAt e g (EuclideanSpace.single x 1) =
      EuclideanSpace.single (Function.update x e (g * x e)) 1 := by
  refine (LinearIsometryEquiv.piLpCongrLeft_single _ _ _).trans ?_
  congr 1
  funext i
  by_cases h : i = e
  · subst h; simp
  · simp [h]

/-- The operator `L₋^g` on the basis: it multiplies the label of the edge by `g⁻¹` on the right. -/
theorem mulRightAt_single (e : E) (g : G) (x : E → G) :
    mulRightAt e g (EuclideanSpace.single x 1) =
      EuclideanSpace.single (Function.update x e (x e * g⁻¹)) 1 := by
  refine (LinearIsometryEquiv.piLpCongrLeft_single _ _ _).trans ?_
  congr 1
  funext i
  by_cases h : i = e
  · subst h; simp
  · simp [h]

/-- The edges of the square lattice on the torus, run to the east and to the north. -/
def squareTorusDir (L : ℕ) [NeZero L] :
    {dir : ZMod L × ZMod L × Fin 2 → ZMod L × ZMod L × Fin 4 //
      ∀ e, (squareTorus L).edge (dir e) = e} :=
  ⟨fun e => (e.1, e.2.1, e.2.2.castLE (by decide)), by
    rintro ⟨x, y, i⟩
    fin_cases i <;> rfl⟩

variable (L : ℕ) [NeZero L]

omit [Fintype G] [DecidableEq G] in
/-- On the square lattice a gauge transformation changes the labels of four edges: the ones that
leave the vertex to the east and to the north, and the ones that enter it from the west and from
the south. -/
theorem gaugeTransform_squareTorus (x y : ZMod L) (g : G) (z : ZMod L × ZMod L × Fin 2 → G) :
    (squareTorus L).gaugeTransform (squareTorusDir L) (x, y) g z =
      Pi.mulSingle (x, y, 1) g * (Pi.mulSingle (x, y, 0) g * z) *
        Pi.mulSingle (x - 1, y, 0) g⁻¹ * Pi.mulSingle (x, y - 1, 1) g⁻¹ := by
  funext ⟨a, b, i⟩
  fin_cases i
  · have h1 : (squareTorus L).vert ((squareTorusDir L).1 (a, b, 0)) = (a, b) := rfl
    have h2 : (squareTorus L).vert ((squareTorus L).flip ((squareTorusDir L).1 (a, b, 0))) =
      (a + 1, b) := rfl
    simp [gaugeTransform, h1, h2, Pi.mulSingle_apply, eq_sub_iff_add_eq]
  · have h1 : (squareTorus L).vert ((squareTorusDir L).1 (a, b, 1)) = (a, b) := rfl
    have h2 : (squareTorus L).vert ((squareTorus L).flip ((squareTorusDir L).1 (a, b, 1))) =
      (a, b + 1) := rfl
    simp [gaugeTransform, h1, h2, Pi.mulSingle_apply, eq_sub_iff_add_eq]

/-- **The star operator of the source**: on the square lattice `A_s` is the average over `g` of the
products of the operators `L₊^g` on the two edges leaving the vertex and `L₋^g` on the two edges
entering it. -/
theorem vertexTerm_squareTorus (x y : ZMod L) :
    (squareTorus L).quantumDoubleVertexTerm (squareTorusDir L) G (x, y) =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, mulLeftAt (x, y, 0) g * mulLeftAt (x, y, 1) g *
        mulRightAt (x - 1, y, 0) g * mulRightAt (x, y - 1, 1) g := by
  ext ψ z
  simp only [vertexTerm_apply, gaugeTransform_squareTorus, smul_apply, sum_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, mul_apply_eq_comp,
    mulLeftAt_apply, mulRightAt_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp

omit [Fintype G] [DecidableEq G] in
/-- The ordered product around a square of the lattice, from its lower left corner. -/
theorem faceHolonomy_squareTorus (x y : ZMod L) (z : ZMod L × ZMod L × Fin 2 → G) :
    (squareTorus L).faceHolonomy (squareTorusDir L) z (x, y, 0) =
      z (x, y, 0) * z (x + 1, y, 1) * (z (x, y + 1, 0))⁻¹ * (z (x, y, 1))⁻¹ := by
  have h0 : squareTorusCorner L (x, y) 0 = (x, y, 0) := by
    simp [squareTorusCorner, squareTorusFace]
  have hstep (n : ℕ) : (((squareTorus L).rot⁻¹ * (squareTorus L).flip) ^ n) (x, y, 0) =
      squareTorusCorner L (x, y) (n • 1) := by
    have := squareTorusFaceStep_iterate L n (x, y) 0
    rw [h0, zero_add] at this
    rw [← Equiv.Perm.iterate_eq_pow]
    exact this
  have hper : Function.minimalPeriod ((squareTorus L).rot⁻¹ * (squareTorus L).flip) (x, y, 0) =
      2 ^ (1 + 1) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine Function.minimalPeriod_eq_prime_pow ?_ ?_ <;>
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, hstep]
    · exact fun h => (by decide : (2 : Fin 4) ≠ 0) (congrArg (fun d => d.2.2) h)
    · exact h0
  rw [faceHolonomy, hper]
  simp only [hstep]
  have e1 : squareTorusCorner L (x, y) 1 = (x + 1, y, 1) := by
    simp [squareTorusCorner, squareTorusFace]
  have e2 : squareTorusCorner L (x, y) 2 = (x + 1, y + 1, 2) := by
    simp [squareTorusCorner, squareTorusFace]
  have e3 : squareTorusCorner L (x, y) 3 = (x, y + 1, 3) := by
    simp [squareTorusCorner, squareTorusFace]
  have v0 (a b : ZMod L) : (squareTorus L).dartValue (squareTorusDir L) z (a, b, 0) = z (a, b, 0) :=
    if_pos rfl
  have v1 (a b : ZMod L) : (squareTorus L).dartValue (squareTorusDir L) z (a, b, 1) = z (a, b, 1) :=
    if_pos rfl
  have v2 (a b : ZMod L) : (squareTorus L).dartValue (squareTorusDir L) z (a, b, 2) =
      (z (a - 1, b, 0))⁻¹ :=
    if_neg fun h => (by decide : (0 : Fin 4) ≠ 2) (congrArg (fun d => d.2.2) h)
  have v3 (a b : ZMod L) : (squareTorus L).dartValue (squareTorusDir L) z (a, b, 3) =
      (z (a, b - 1, 1))⁻¹ :=
    if_neg fun h => (by decide : (1 : Fin 4) ≠ 3) (congrArg (fun d => d.2.2) h)
  have hr : List.range (2 ^ (1 + 1)) = [0, 1, 2, 3] := by decide
  rw [hr]
  change (squareTorus L).dartValue (squareTorusDir L) z (squareTorusCorner L (x, y) 0) *
    ((squareTorus L).dartValue (squareTorusDir L) z (squareTorusCorner L (x, y) 1) *
    ((squareTorus L).dartValue (squareTorusDir L) z (squareTorusCorner L (x, y) 2) *
    ((squareTorus L).dartValue (squareTorusDir L) z (squareTorusCorner L (x, y) 3) * 1))) = _
  rw [h0, e1, e2, e3, v0, v1, v2, v3]
  simp [mul_assoc]

/-- **The plaquette operator of the source**: on the square lattice `B_p` is the sum over the
`h₁ h₂ h₃ h₄ = 1` of the products of the operators `T₊^h` on the bottom and right sides of the
square and `T₋^h` on its top and left sides. -/
theorem faceTerm_squareTorus (x y : ZMod L) :
    (squareTorus L).quantumDoubleFaceTerm (squareTorusDir L) G (x, y) =
      ∑ h : Fin 4 → G with h 0 * h 1 * h 2 * h 3 = 1,
        labelAt (x, y, 0) (h 0) * labelAt (x + 1, y, 1) (h 1) *
          labelAt (x, y + 1, 0) (h 2)⁻¹ * labelAt (x, y, 1) (h 3)⁻¹ := by
  classical
  have hface : (squareTorus L).face (x, y, 0) = (x, y) := rfl
  ext ψ z
  have hiff : (∀ d, (squareTorus L).face d = (x, y) →
      (squareTorus L).faceHolonomy (squareTorusDir L) z d = 1) ↔
      z (x, y, 0) * z (x + 1, y, 1) * (z (x, y + 1, 0))⁻¹ * (z (x, y, 1))⁻¹ = 1 := by
    rw [← faceHolonomy_squareTorus, ← forall_faceHolonomy_eq_one_iff, hface]
  simp only [faceTerm_apply, hiff, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    mul_apply_eq_comp, labelAt_apply, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  have key (h : Fin 4 → G) (hh : ((if z (x, y, 0) = h 0 then 1 else 0) *
      (if z (x + 1, y, 1) = h 1 then 1 else 0) * (if z (x, y + 1, 0) = (h 2)⁻¹ then 1 else 0) *
      (if z (x, y, 1) = (h 3)⁻¹ then 1 else 0) : ℂ) ≠ 0) :
      h = ![z (x, y, 0), z (x + 1, y, 1), (z (x, y + 1, 0))⁻¹, (z (x, y, 1))⁻¹] := by
    simp only [ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_not] at hh
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hh
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  by_cases hz : z (x, y, 0) * z (x + 1, y, 1) * (z (x, y + 1, 0))⁻¹ * (z (x, y, 1))⁻¹ = 1
  · rw [if_pos hz, Finset.sum_eq_single _ fun h _ hne => not_not.1 fun hh => hne (key h hh)]
    · simp
    · simp [hz]
  · rw [if_neg hz, Finset.sum_eq_zero fun h hh => not_not.1 fun h0 => hz ?_]
    have := (Finset.mem_filter.1 hh).2
    rwa [key h h0] at this

end SquareLattice

section Tetrahedron

open Quantum.QuantumDouble TriangulationB

/-- The edges of the tetrahedron map, run from the smaller to the larger vertex. -/
def tetrahedronDir : {dir : Fin 6 → Fin 12 // ∀ e, tetrahedron.edge (dir e) = e} :=
  ⟨![0, 1, 2, 4, 5, 8], by decide⟩

/-- The edge of the boundary of the 3-simplex with the same ends as an edge of the map. -/
def tetrahedronSimplex : Fin 6 → (simplexBoundaryB 2).Simplex 1 :=
  ![tetrahedronEdge 0 1 (by decide), tetrahedronEdge 0 2 (by decide),
    tetrahedronEdge 0 3 (by decide), tetrahedronEdge 1 3 (by decide),
    tetrahedronEdge 1 2 (by decide), tetrahedronEdge 2 3 (by decide)]

/-- The two ends of such an edge. -/
theorem tetrahedronEdge_vertex (a b : Fin 4) (h : a < b) :
    (tetrahedronEdge a b h).vertex 0 = a ∧ (tetrahedronEdge a b h).vertex 1 = b := by
  have hu := Finset.orderEmbOfFin_unique (tetrahedronEdge a b h).2.2 (f := ![a, b])
    (fun i => by
      fin_cases i
      · exact Finset.mem_insert_self a {b}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | exact h)
  exact ⟨(congrFun hu 0).symm, (congrFun hu 1).symm⟩

variable {H : Type*} [Group H]

/-- The gauge transformations of the triangulation on such an edge. -/
theorem act_tetrahedronEdge (a b : Fin 4) (h : a < b) (v : Fin 4) (g : H)
    (x : (simplexBoundaryB 2).Simplex 1 → H) :
    act (fun _ => false) v g x (tetrahedronEdge a b h) =
      (if v = a then g else 1) * x (tetrahedronEdge a b h) * (if v = b then g⁻¹ else 1) := by
  obtain ⟨h0, h1⟩ := tetrahedronEdge_vertex a b h
  have e0 : tail (fun _ => false) (tetrahedronEdge a b h) = a := h0
  have e1 : head (fun _ => false) (tetrahedronEdge a b h) = b := h1
  unfold act
  rw [e0, e1]
  have hab : a ≠ b := h.ne
  by_cases hva : v = a
  · subst hva
    rw [if_pos (Eq.refl v), if_neg hab, mul_one]
    exact if_pos rfl
  · by_cases hvb : v = b
    · subst hvb
      rw [if_neg hva, if_pos (Eq.refl v), one_mul]
      exact (if_neg hva).trans (if_pos rfl)
    · rw [if_neg hva, if_neg hvb, one_mul, mul_one]
      exact (if_neg hva).trans (if_neg hvb)

/-- The gauge transformations of the map are those of the triangulation. -/
theorem gaugeTransform_tetrahedron (v : Fin 4) (g : H)
    (x : (simplexBoundaryB 2).Simplex 1 → H) :
    tetrahedron.gaugeTransform tetrahedronDir v g (x ∘ tetrahedronSimplex) =
      (act (fun _ => false) v g x) ∘ tetrahedronSimplex := by
  funext e
  fin_cases e <;> refine Eq.trans ?_ (act_tetrahedronEdge _ _ (by decide) v g x).symm <;>
    fin_cases v <;>
      simp [gaugeTransform, tetrahedronSimplex, tetrahedronDir, tetrahedron, ofTables]

/-- The faces of the map are the triangles of the triangulation, with the same condition of
trivial holonomy. -/
theorem faceHolonomy_tetrahedron (f : Fin 4) (x : (simplexBoundaryB 2).Simplex 1 → H) :
    (∀ d, tetrahedron.face d = f →
        tetrahedron.faceHolonomy tetrahedronDir (x ∘ tetrahedronSimplex) d = 1) ↔
      holonomy (simplexBoundaryB.orientation 2) (fun _ => false) x
        (simplexBoundaryB.facet (![3, 1, 2, 0] f)) = 1 := by
  have hstart : tetrahedron.face (![0, 1, 2, 4] f) = f := by revert f; decide
  have hper : ∀ f : Fin 4, Function.minimalPeriod (tetrahedron.rot⁻¹ * tetrahedron.flip)
      (![0, 1, 2, 4] f) = 3 := by
    intro f
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine Function.minimalPeriod_eq_prime ?_ ?_
    · unfold Function.IsPeriodicPt Function.IsFixedPt; revert f; decide
    · unfold Function.IsFixedPt; revert f; decide
  conv_lhs => rw [← hstart]
  rw [forall_faceHolonomy_eq_one_iff, Quantum.QuantumDouble.holonomy_eq_one_iff, faceHolonomy,
    hper f]
  simp only [upHolonomy, upLabel, facet_edge, Bool.false_eq_true, if_false]
  have key' : ∀ a b c : H, a * (b * c⁻¹) = 1 ↔ a * b * c⁻¹ = 1 := fun a b c => by rw [mul_assoc]
  have key : ∀ a b c : H, a * (b⁻¹ * c⁻¹) = 1 ↔ c * b * a⁻¹ = 1 := fun a b c => by
    rw [← inv_eq_one, show (a * (b⁻¹ * c⁻¹))⁻¹ = c * b * a⁻¹ by group]
  fin_cases f <;>
    simp [List.range_succ, dartValue, tetrahedronDir, tetrahedronSimplex, tetrahedron, ofTables,
      Fin.succAbove, Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.inv_def] <;>
    first
      | rfl
      | exact key _ _ _
      | exact key' _ _ _

/-- The six edges of the map are the six edges of the boundary of the 3-simplex. -/
theorem tetrahedronSimplex_bijective : Function.Bijective tetrahedronSimplex := by
  constructor
  · intro i j hij
    let ends : Fin 6 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 3}, {1, 3}, {1, 2}, {2, 3}]
    have hv : ∀ i, (tetrahedronSimplex i).1 = ends i := fun i => by fin_cases i <;> rfl
    have h : ends i = ends j := (hv i).symm.trans ((congrArg Subtype.val hij).trans (hv j))
    exact (show ∀ i j, ends i = ends j → i = j by decide) i j h
  · intro t
    have ht := eq_tetrahedronEdge t
    have hlt : t.vertex 0 < t.vertex 1 := t.vertex.strictMono (by decide)
    have key : ∀ (a b : Fin 4) (h : a < b), ∃ e, tetrahedronSimplex e = tetrahedronEdge a b h := by
      intro a b h
      fin_cases a <;> fin_cases b <;> first
        | exact absurd h (by decide)
        | exact ⟨0, rfl⟩
        | exact ⟨1, rfl⟩
        | exact ⟨2, rfl⟩
        | exact ⟨3, rfl⟩
        | exact ⟨4, rfl⟩
        | exact ⟨5, rfl⟩
    obtain ⟨e, he⟩ := key _ _ hlt
    exact ⟨e, he.trans ht.symm⟩

/-- The two quantum double Hamiltonians are one operator, read through this bijection. -/
theorem hamiltonian_tetrahedron [Fintype H] [DecidableEq H]
    (ψ : EuclideanSpace ℂ ((simplexBoundaryB 2).Simplex 1 → H))
    (x : (simplexBoundaryB 2).Simplex 1 → H) :
    (tetrahedron.quantumDoubleHamiltonian tetrahedronDir H (WithLp.toLp 2 fun y : Fin 6 → H =>
        ψ.ofLp (y ∘ (Equiv.ofBijective _ tetrahedronSimplex_bijective).symm))).ofLp
        (x ∘ tetrahedronSimplex) =
      (Quantum.quantumDoubleHamiltonian (simplexBoundaryB 2) (simplexBoundaryB.orientation 2)
        (fun _ => false) H ψ).ofLp x := by
  classical
  have hinv : ∀ y : (simplexBoundaryB 2).Simplex 1 → H,
      (y ∘ tetrahedronSimplex) ∘ (Equiv.ofBijective _ tetrahedronSimplex_bijective).symm = y := by
    intro y
    funext t
    exact congrArg y ((Equiv.ofBijective _ tetrahedronSimplex_bijective).apply_symm_apply t)
  have hbij : Function.Bijective fun f : Fin 4 =>
      simplexBoundaryB.facet (n := 2) (![3, 1, 2, 0] f) := by
    have h4 : Function.Bijective (![3, 1, 2, 0] : Fin 4 → Fin 4) := by decide
    exact (simplexBoundaryB.facetEquiv 2).bijective.comp h4
  simp only [quantumDoubleHamiltonian, Quantum.quantumDoubleHamiltonian, sub_apply, neg_apply,
    sum_apply, WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_sum, Pi.sub_apply, Pi.neg_apply,
    Finset.sum_apply]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [vertexTerm_apply]
    refine Eq.trans ?_ (Quantum.QuantumDouble.vertexTerm_apply (T := simplexBoundaryB 2)
      (fun _ => false) v ψ x).symm
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    change ψ.ofLp _ = _
    rw [gaugeTransform_tetrahedron, hinv]
  · refine Fintype.sum_bijective _ hbij _ _ fun f => ?_
    rw [faceTerm_apply, Quantum.QuantumDouble.faceTerm_apply]
    simp only [faceHolonomy_tetrahedron]
    congr 1
    change ψ.ofLp _ = _
    rw [hinv]

end Tetrahedron

section Segment

/-- On a single edge with the group of units of `ℤ`, a basis state is no ground state: the vertex
term does not fix it. -/
theorem vertexTerm_segment_ne :
    segmentSphere.quantumDoubleVertexTerm ⟨fun _ => 0, by decide⟩ ℤˣ 0
        (EuclideanSpace.single (fun _ => 1) 1) ≠ EuclideanSpace.single (fun _ => 1) 1 := by
  intro h
  have h1 := congrArg (fun ψ => ψ.ofLp fun _ => (-1 : ℤˣ)) h
  simp [vertexTerm_apply, gaugeTransform, segmentSphere, ofTables, funext_iff] at h1

/-- The uniform state is fixed by it. -/
theorem vertexTerm_segment_uniform :
    segmentSphere.quantumDoubleVertexTerm ⟨fun _ => 0, by decide⟩ ℤˣ 0
        (WithLp.toLp 2 fun _ => (1 : ℂ)) = WithLp.toLp 2 fun _ => 1 := by
  ext y
  simp [vertexTerm_apply]

/-- On a single edge every labelling has trivial holonomy, so the uniform state has energy
`-(2 + 1)`. -/
theorem hamiltonian_segment_uniform :
    segmentSphere.quantumDoubleHamiltonian ⟨fun _ => 0, by decide⟩ ℤˣ
        (WithLp.toLp 2 fun _ => (1 : ℂ)) = WithLp.toLp 2 fun _ => -3 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hper : ∀ d, Function.minimalPeriod (segmentSphere.rot⁻¹ * segmentSphere.flip) d = 2 := by
    intro d
    refine Function.minimalPeriod_eq_prime ?_ ?_
    · unfold Function.IsPeriodicPt Function.IsFixedPt; revert d; decide
    · unfold Function.IsFixedPt; revert d; decide
  have hhol : ∀ (x : Fin 1 → ℤˣ) d,
      segmentSphere.faceHolonomy ⟨fun _ => 0, by decide⟩ x d = 1 := by
    intro x d
    rw [faceHolonomy, hper]
    revert x d
    decide
  ext y
  simp [quantumDoubleHamiltonian, vertexTerm_apply, faceTerm_apply, hhol]
  norm_num

end Segment

end KitaevMapTest

end CombinatorialMapB
