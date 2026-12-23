import Canon.Lemmas.KhovanovRozansky.ExteriorTwist
import Canon.Lemmas.KhovanovRozansky.VertexSyzygy
import Canon.Topology.Knot.KhovanovRozansky.GraphHomology
import Canon.Topology.Knot.KhovanovRozansky.VertexDuplex.Sanity

/-!
# Tests: the homology of a MOY graph

The ring of coefficients of `C(Γ)`, which holds the symmetric polynomials in the variables of an
edge and not the variables of a thick edge, with the loop labelled `1` as the example `k[x]/(xⁿ)`
and the loop labelled `i` as `H*(Gr(i, n))`; the differential of `C(Γ)`, its values on the
generators, its square, which is zero for a closed graph, and the homotopies that make the
elements `g_i(v)` and `σ_i(v)` act by zero on the homology; the `ℤ`-degree, in which the generator
`e_{v,i}` has degree `2i + 1 - n` and the differential is homogeneous of degree `n + 1`; the unit
of `C(Γ)`, which is a cycle only when every `g_i(v)` is zero in the ring of coefficients; the
independence of the homology of the choice of the `g_i(v)` over a ring that contains the rational
numbers; the homology of a graph without vertices; a class that is not zero in the homology of
the theta graph for `sl₄`; and, for the digon graph for `sl₄`, the unit, which is not a cycle, and
a cycle that is not zero and whose class in the homology is zero.
-/

namespace MOYGraph

namespace gradedHomology

universe u

open MvPolynomial

/-! ### The ring of coefficients -/

section Ring

/-- The relation of a loop, as a polynomial. -/
theorem coe_loopRelation {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] (o : Γ.O)
    (j : Fin (Γ.loopLabel o)) :
    (loopRelation Γ k o j).1 = rename (Sigma.mk (Sum.inr o))
      (hsymm (Fin (Γ.loopLabel o)) k (n - Γ.loopLabel o + 1 + j)) :=
  rfl

/-- Property. The ring of coefficients of `C(Γ)` has an augmentation, a homomorphism to the ground
ring that takes the class of a polynomial to its constant coefficient: the relations of the loops
have no constant coefficient. -/
theorem exists_augmentation {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] :
    ∃ ε : Coefficients Γ k →ₐ[k] k, ∀ x, ε (toCoefficients Γ k x) = constantCoeff x.1 := by
  obtain ⟨ε, hε⟩ := exists_algHom_quotient_span_range (symmetricRing Γ k)
    (fun x : Σ o, Fin (Γ.loopLabel o) => loopRelation Γ k x.1 x.2)
    (aeval (fun _ => 0) : MvPolynomial (Σ c, Fin (size Γ c)) k →ₐ[k] k) fun x => by
      rw [coe_loopRelation, aeval_rename, ← Pi.zero_def, Pi.zero_comp, aeval_zero,
        constantCoeff_hsymm k _ (by omega), map_zero]
  exact ⟨ε, fun x => (hε x).trans (aeval_zero x.1)⟩

/-- Property. Over a nonzero ground ring the ring of coefficients of `C(Γ)` is not zero. -/
theorem nontrivial_coefficients {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    [Nontrivial k] : Nontrivial (Coefficients Γ k) := by
  obtain ⟨ε, -⟩ := exists_augmentation Γ k
  exact ε.toRingHom.domain_nontrivial

/-- The relation of the loop of the graph with one loop labelled `1` is `xⁿ`, where `x` is the
variable of the loop. -/
theorem loopRelation_unknot (n : ℕ) (h : 0 < 1 ∧ 1 < n) (k : Type u) [CommRing k]
    (v : Σ c, Fin (size (unknot n 1 h) c)) (o : (unknot n 1 h).O)
    (j : Fin ((unknot n 1 h).loopLabel o)) : (loopRelation (unknot n 1 h) k o j).1 = X v ^ n := by
  obtain ⟨c, i⟩ := v
  rcases c with e | o'
  · exact e.elim
  · rw [coe_loopRelation, rename_sigmaMk_hsymm k (size (unknot n 1 h)) (Sum.inr o') rfl i]
    have h1 : (unknot n 1 h).loopLabel o = 1 := rfl
    exact congrArg _ (by have := j.2; have := h.2; omega)

/-- Example. The variable of the loop of the graph with one loop labelled `1` is an element of
the ring of the polynomials symmetric in the variables of each edge and of each loop. -/
theorem exists_eq_X_unknot (n : ℕ) (h : 0 < 1 ∧ 1 < n) (k : Type u) [CommRing k]
    (v : Σ c, Fin (size (unknot n 1 h) c)) :
    ∃ x : symmetricRing (unknot n 1 h) k, x.1 = X v := by
  obtain ⟨c, i⟩ := v
  rcases c with e | o
  · exact e.elim
  · exact ⟨⟨_, X_mem_blockSymmetric k (size (unknot n 1 h)) (Sum.inr o) rfl i⟩, rfl⟩

/-- Property. A symmetric polynomial in the variables of one edge or of one loop is an element of
the ring of the polynomials symmetric in the variables of each edge and of each loop. -/
theorem rename_sigmaMk_mem_symmetricRing {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (c : Γ.E ⊕ Γ.O) {p : MvPolynomial (Fin (size Γ c)) k} (hp : p.IsSymmetric) :
    rename (Sigma.mk c) p ∈ symmetricRing Γ k :=
  rename_sigmaMk_mem_blockSymmetric k (size Γ) c hp

/-- Property. Over a nonzero ground ring a variable of an edge or of a loop is an element of the
ring of the polynomials symmetric in the variables of each edge and of each loop only when the
label is `1`: for a thick edge the ring contains the symmetric polynomials in the variables of the
edge, and not the variables. -/
theorem X_mem_symmetricRing_iff {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] [Nontrivial k]
    (v : Σ c, Fin (size Γ c)) : X v ∈ symmetricRing Γ k ↔ size Γ v.1 = 1 := by
  obtain ⟨c, i⟩ := v
  refine ⟨fun h => ?_, fun h => X_mem_blockSymmetric k (size Γ) c h i⟩
  by_contra hc
  have hc' : size Γ c ≠ 1 := hc
  have h2 : Nontrivial (Fin (size Γ c)) := Fin.nontrivial_iff_two_le.2 (by have := i.2; omega)
  obtain ⟨j, hj⟩ := exists_ne i
  classical
  have h3 := h
  simp only [symmetricRing, blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer,
    AlgHom.id_apply] at h3
  have h4 := h3 (Function.update (fun _ => 1) c (Equiv.swap i j))
  rw [rename_X] at h4
  have h5 := X_injective h4
  simp only [Equiv.sigmaCongrRight_apply, Function.update_self, Equiv.swap_apply_left] at h5
  exact hj (eq_of_heq (Sigma.mk.inj_iff.1 h5).2)

/-- Value. For the graph with one loop labelled `1` the ring of coefficients is
`k[x]/(xⁿ) = H*(ℂPⁿ⁻¹)`: the `n`-th power of the variable `x` of the loop is zero in it. -/
theorem toCoefficients_unknot_pow (n : ℕ) (h : 0 < 1 ∧ 1 < n) (k : Type u) [CommRing k]
    (v : Σ c, Fin (size (unknot n 1 h) c)) (x : symmetricRing (unknot n 1 h) k)
    (hx : x.1 = X v) : toCoefficients (unknot n 1 h) k (x ^ n) = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨(), ⟨0, Nat.one_pos⟩⟩,
    Subtype.ext ?_⟩)
  rw [loopRelation_unknot n h k v, SubmonoidClass.coe_pow, hx]

/-- Value. For the graph with one loop labelled `1` the ring of coefficients is
`k[x]/(xⁿ) = H*(ℂPⁿ⁻¹)`: the power `xⁿ⁻¹` of the variable `x` of the loop is not zero in it. -/
theorem toCoefficients_unknot_pow_pred_ne_zero (n : ℕ) (h : 0 < 1 ∧ 1 < n) (k : Type u)
    [CommRing k] [Nontrivial k] (v : Σ c, Fin (size (unknot n 1 h) c))
    (x : symmetricRing (unknot n 1 h) k) (hx : x.1 = X v) :
    toCoefficients (unknot n 1 h) k (x ^ (n - 1)) ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have h1 := congrArg (fun y : symmetricRing (unknot n 1 h) k =>
    coeff (Finsupp.single v (n - 1)) y.1) hc
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, loopRelation_unknot n h k v,
    SubmonoidClass.coe_pow, hx, coeff_sum, X_pow_eq_monomial, coeff_mul_monomial',
    coeff_monomial, if_true] at h1
  rw [Finset.sum_eq_zero fun i _ => if_neg fun hle => by
    have := hle v
    simp only [Finsupp.single_eq_same] at this
    omega] at h1
  exact zero_ne_one h1

/-- The images in the ring of coefficients of `C(Γ)` of elements of the rings of two vertices
agree when the polynomials agree after the variables of each edge at the two vertices are
identified with the variables of that edge. -/
theorem ofVertex_eq_ofVertex {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] {v w : Γ.V}
    {y : Γ.vertexRing k v} {z : Γ.vertexRing k w}
    (h : rename (fun x : Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1) =>
        (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size Γ c))) y.1 =
      rename (fun x : Σ d : Γ.DartsAt w, Fin (Γ.label d.1.1) =>
        (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size Γ c))) z.1) :
    ofVertex Γ k v y = ofVertex Γ k w z :=
  congrArg (toCoefficients Γ k) (Subtype.ext h)

/-- The images in the ring of coefficients of `C(Γ)` of elements of the rings of two vertices
add up to zero when the polynomials do after the variables of each edge at the two vertices are
identified with the variables of that edge. -/
theorem ofVertex_add_ofVertex {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] {v w : Γ.V}
    {y : Γ.vertexRing k v} {z : Γ.vertexRing k w}
    (h : rename (fun x : Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1) =>
        (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size Γ c))) y.1 +
      rename (fun x : Σ d : Γ.DartsAt w, Fin (Γ.label d.1.1) =>
        (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size Γ c))) z.1 = 0) :
    ofVertex Γ k v y + ofVertex Γ k w z = 0 :=
  (map_add (toCoefficients Γ k) _ _).symm.trans
    ((congrArg (toCoefficients Γ k) (Subtype.ext h)).trans (map_zero _))

/-- Property. An augmentation of the ring of coefficients of `C(Γ)` takes the image of an element
of the ring of a vertex to its constant coefficient. -/
theorem augmentation_ofVertex {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (ε : Coefficients Γ k →ₐ[k] k) (hε : ∀ x, ε (toCoefficients Γ k x) = constantCoeff x.1)
    (v : Γ.V) (y : Γ.vertexRing k v) : ε (ofVertex Γ k v y) = constantCoeff y.1 :=
  (hε _).trans (constantCoeff_rename _ _)

/-- Property. For each loop `o` labelled `i`, the ring `H*(Gr(i, n))` of the library maps to the
ring of coefficients of `C(Γ)`, a symmetric polynomial in `i` variables going to the same
polynomial in the variables of the loop: the relations of the loop are those of `H*(Gr(i, n))`. -/
theorem exists_algHom_grassmannianCohomology {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (o : Γ.O) :
    ∃ φ : grassmannianCohomology k (Γ.loopLabel o) n →ₐ[k] Coefficients Γ k,
      ∀ (p : symmetricSubalgebra (Fin (Γ.loopLabel o)) k) (x : symmetricRing Γ k),
        x.1 = rename (Sigma.mk (Sum.inr o)) p.1 →
          φ (Ideal.Quotient.mk _ p) = toCoefficients Γ k x := by
  let ψ : symmetricSubalgebra (Fin (Γ.loopLabel o)) k →ₐ[k] symmetricRing Γ k :=
    AlgHom.codRestrict ((rename fun j : Fin (Γ.loopLabel o) =>
        (⟨Sum.inr o, j⟩ : Σ c, Fin (size Γ c))).comp
      (symmetricSubalgebra (Fin (Γ.loopLabel o)) k).val) _ fun p =>
      rename_sigmaMk_mem_blockSymmetric k (size Γ) (Sum.inr o)
        ((mem_symmetricSubalgebra p.1).1 p.2)
  have hI : ∀ a ∈ (if n < Γ.loopLabel o then ⊤ else Ideal.span (Set.range fun j :
      Fin (Γ.loopLabel o) => (⟨hsymm (Fin (Γ.loopLabel o)) k (n - Γ.loopLabel o + 1 + j),
        (mem_symmetricSubalgebra _).2 (hsymm_isSymmetric _ _ _)⟩ :
          symmetricSubalgebra (Fin (Γ.loopLabel o)) k)) : Ideal _),
      ((toCoefficients Γ k).comp ψ) a = 0 := by
    rw [if_neg (not_lt.2 (Γ.loopLabel_mem o).2.le)]
    intro a ha
    refine (Ideal.span_le (I := RingHom.ker ((toCoefficients Γ k).comp ψ).toRingHom)).2 ?_ ha
    rintro _ ⟨j, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨o, j⟩, rfl⟩)
  exact ⟨Ideal.Quotient.liftₐ _ ((toCoefficients Γ k).comp ψ) hI, fun p x hx =>
    congrArg (toCoefficients Γ k) (Subtype.ext hx.symm)⟩

/-- Value. For the graph with one loop labelled `i` the ring of coefficients is the ring
`H*(Gr(i, n))` of the library: an isomorphism sends the class of a symmetric polynomial in `i`
variables to the class of the same polynomial in the variables of the loop. -/
theorem exists_algEquiv_grassmannianCohomology_unknot (n i : ℕ) (h : 0 < i ∧ i < n) (k : Type u)
    [CommRing k] :
    ∃ φ : grassmannianCohomology k i n ≃ₐ[k] Coefficients (unknot n i h) k,
      ∀ (p : symmetricSubalgebra (Fin i) k) (x : symmetricRing (unknot n i h) k),
        x.1 = rename (Sigma.mk (Sum.inr ())) p.1 →
          φ (Ideal.Quotient.mk _ p) = toCoefficients (unknot n i h) k x := by
  let e : Fin i ≃ Σ c, Fin (size (unknot n i h) c) :=
    { toFun := fun j => ⟨Sum.inr (), j⟩
      invFun := fun x => match x with
        | ⟨.inl a, _⟩ => a.elim
        | ⟨.inr _, j⟩ => j
      left_inv := fun j => rfl
      right_inv := by rintro ⟨a | ⟨⟩, j⟩; exacts [a.elim, rfl] }
  let ψ : symmetricSubalgebra (Fin i) k →ₐ[k] symmetricRing (unknot n i h) k :=
    AlgHom.codRestrict ((rename e).comp (symmetricSubalgebra (Fin i) k).val) _ fun p =>
      rename_sigmaMk_mem_blockSymmetric k (size (unknot n i h)) (Sum.inr ())
        ((mem_symmetricSubalgebra p.1).1 p.2)
  let ψ' : symmetricRing (unknot n i h) k →ₐ[k] symmetricSubalgebra (Fin i) k :=
    AlgHom.codRestrict ((rename e.symm).comp (symmetricRing (unknot n i h) k).val) _ fun x =>
      (mem_symmetricSubalgebra _).2 fun τ => by
        have hx := x.2
        simp only [symmetricRing, blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer,
          AlgHom.id_apply] at hx
        have h1 := hx (fun c => match c with
          | .inl a => a.elim
          | .inr _ => τ)
        show rename τ (rename e.symm x.1) = rename e.symm x.1
        rw [rename_rename]
        conv_rhs => rw [← h1, rename_rename]
        congr 2
        funext y
        rcases y with ⟨a | ⟨⟩, j⟩
        exacts [a.elim, rfl]
  let Ψ : symmetricSubalgebra (Fin i) k ≃ₐ[k] symmetricRing (unknot n i h) k :=
    AlgEquiv.ofAlgHom ψ ψ'
      (AlgHom.ext fun x => Subtype.ext (by
        show rename e (rename e.symm x.1) = x.1
        rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]))
      (AlgHom.ext fun p => Subtype.ext (by
        show rename e.symm (rename e p.1) = p.1
        rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]))
  have hJ : Ideal.span (Set.range fun x : Σ o, Fin ((unknot n i h).loopLabel o) =>
      loopRelation (unknot n i h) k x.1 x.2) =
      Ideal.map (Ψ : symmetricSubalgebra (Fin i) k →+* symmetricRing (unknot n i h) k)
        (if n < i then ⊤ else Ideal.span (Set.range fun j : Fin i =>
          (⟨hsymm (Fin i) k (n - i + 1 + j),
            (mem_symmetricSubalgebra _).2 (hsymm_isSymmetric _ _ _)⟩ :
              symmetricSubalgebra (Fin i) k))) := by
    rw [if_neg (not_lt.2 h.2.le), Ideal.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨⟨o, j⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, Subtype.ext rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨(), j⟩, Subtype.ext rfl⟩
  exact ⟨Ideal.quotientEquivAlg _ _ Ψ hJ, fun p x hx =>
    congrArg (toCoefficients (unknot n i h) k) (Subtype.ext hx.symm)⟩

/-- Property. In a graph without loops no relation is imposed on the ring of coefficients of
`C(Γ)`: it is the ring of the polynomials that are symmetric in the variables of each edge. -/
theorem toCoefficients_injective_of_isEmpty {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    [IsEmpty Γ.O] : Function.Injective (toCoefficients Γ k) := fun x y h => by
  have h1 : x - y ∈ Ideal.span (Set.range fun x : Σ o, Fin (Γ.loopLabel o) =>
      loopRelation Γ k x.1 x.2) := Ideal.Quotient.eq.1 h
  rw [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot] at h1
  exact sub_eq_zero.1 h1

end Ring

/-! ### The differential -/

section Differential

/-- Value. The differential of `C(Γ)` sends the unit `1` to `∑ g_i(v) e_{v,i}`: the first map of
each factor `R_v --g_i--> R_v --σ_i--> R_v` of `C_v` is the multiplication by `g_i`. -/
theorem differential_one {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) :
    differential g 1 = ∑ p : Index Γ, ofVertex Γ k p.1 (g p.1 p.2) • basisVector Γ k p :=
  (ExteriorAlgebra.wedge_add_contract_one _ _).trans (ExteriorAlgebra.ι_eq_sum_smul_ι_single _)

/-- Value. The differential of `C(Γ)` sends the generator `e_{v,i}` to
`σ_{i+1}(v) + (∑ g_j(w) e_{w,j}) ∧ e_{v,i}`: the second map of the factor
`R_v --g_i--> R_v --σ_i--> R_v` of `C_v` is the multiplication by the difference of the
elementary symmetric polynomials of the outgoing and of the incoming variables, the factors
being counted from zero and the polynomials from degree one. -/
theorem differential_basisVector {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) (p : Index Γ) :
    differential g (basisVector Γ k p) =
      algebraMap (Coefficients Γ k) (Space Γ k)
          (ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1))) +
        differential g 1 * basisVector Γ k p := by
  rw [add_comm]
  exact (ExteriorAlgebra.wedge_add_contract_ι_single _ _ p).trans
    (congrArg (· * basisVector Γ k p + _) (ExteriorAlgebra.wedge_add_contract_one _ _).symm)

/-- Property. The differential of `C(Γ)` squares to the multiplication by the sum over the
vertices of the elements `∑ g_i(v) σ_i(v)`, which are the potentials `w_v` for a choice of the
`g_i(v)` as in the factorizations `C_v`. -/
theorem differential_differential {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) (x : Space Γ k) :
    differential g (differential g x) =
      (∑ v, ofVertex Γ k v (∑ i, g v i * vertexDuplex.sigma Γ k v (i + 1))) • x := by
  refine (ExteriorAlgebra.wedge_add_contract_wedge_add_contract _ _ x).trans ?_
  rw [Fintype.sum_sigma]
  simp only [map_sum, map_mul, mul_comm]

/-- Property. The potentials of the vertices add up to zero in the ring of
coefficients of `C(Γ)`: a variable of an edge enters the potential of the tail of the edge with
the sign `+` and the potential of its head with the sign `-`. -/
theorem sum_ofVertex_potential {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] :
    ∑ v, ofVertex Γ k v (vertexDuplex.potential Γ k v) = 0 := by
  have key : ∀ v, (rename fun x : Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1) =>
      (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size Γ c))) (vertexDuplex.potential Γ k v).1 =
      ∑ d : Γ.DartsAt v, ∑ j : Fin (Γ.label d.1.1),
        (if d.1.2 then -1 else 1) * X (⟨Sum.inl d.1.1, j⟩ : Σ c, Fin (size Γ c)) ^ (n + 1) := by
    intro v
    show rename _ (vertexDuplex.potentialOf k (vertexDuplex.isOut Γ v) (n + 1)) = _
    rw [vertexDuplex.potentialOf, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib, map_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
    rcases d with ⟨⟨e, b⟩, hd⟩
    cases b <;> simp [vertexDuplex.isOut]
  have h := Fintype.sum_fiberwise Γ.dartEnd fun d : Γ.E × Bool =>
    ∑ j : Fin (Γ.label d.1),
      (if d.2 then -1 else 1) * (X (⟨Sum.inl d.1, j⟩ : Σ c, Fin (size Γ c)) :
        MvPolynomial (Σ c, Fin (size Γ c)) k) ^ (n + 1)
  simp only [ofVertex, AlgHom.comp_apply]
  rw [← map_sum]
  refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
  rw [AddSubmonoidClass.coe_finsetSum]
  refine (Finset.sum_congr rfl fun v _ => key v).trans ?_
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by simp

/-- Example. In a MOY graph whose labels are at most `n/2`, as in the source, a choice of the
sequences `g_i(v)` exists, so that `C(Γ)` and its homology are defined: the potential `w_v` is a
combination `∑ g_i(v) σ_i(v)`, and the homogeneous components of degree `2(n - i)` of the
`g_i(v)` give it again. -/
theorem exists_isChoice {n : ℕ} (Γ : MOYGraph n) (k : Type) [CommRing k]
    (hΓ : ∀ e, 2 * Γ.label e ≤ n) :
    ∃ g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v, IsChoice g := by
  choose g₀ hg₀ using fun v => vertexDuplex.exists_sum_eq Γ (k := k) v hΓ
  choose g hg using fun v => vertexDuplex.exists_mem_evenGrading_of_sum_eq Γ k v (g₀ v) (hg₀ v)
  exact ⟨g, hg⟩

/-- Non-example. For the digon graph for `sl₄` the zero sequences are not a choice: the potential
of a vertex is not zero. -/
theorem not_isChoice_zero_digon :
    ¬ IsChoice (fun _ _ => 0 : ∀ v, Fin (vertexDuplex.length (digon 4 (Nat.le_succ 3)) v) →
      (digon 4 (Nat.le_succ 3)).vertexRing ℚ v) :=
  fun h => vertexDuplex.potential_digon_ne_zero (h (0 : Fin 2)).2

/-- Property. For a choice of the `g_i(v)` as in the factorizations `C_v`,
with `w_v = ∑ g_i(v) σ_i(v)` at every vertex, the differential of `C(Γ)` squares to zero: `C(Γ)`
is a 2-periodic complex. -/
theorem differential_comp_differential {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v)
    (hg : IsChoice g) : differential g ∘ₗ differential g = 0 :=
  LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, differential_differential, Finset.sum_congr rfl fun v _ => by
      rw [(hg v).2], sum_ofVertex_potential Γ k, zero_smul, LinearMap.zero_apply]

/-- Property. The differential of `C(Γ)` exchanges the even part and the odd part of the exterior
algebra. -/
theorem differential_mem_evenOdd {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) (e : ZMod 2) {x : Space Γ k}
    (hx : x ∈ CliffordAlgebra.evenOdd 0 e) :
    differential g x ∈ CliffordAlgebra.evenOdd 0 (e + 1) :=
  CliffordAlgebra.wedge_add_contract_mem_evenOddPart _ _ rfl hx

/-- Property. The elements `σ_i(out) - σ_i(in)` of the vertices act by zero on the homology of
`C(Γ)`: the product of such an element and a cycle is the boundary of the exterior product of
the generator `e_{v,i}` and the cycle. -/
theorem smul_sigma_mem_range_differential {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) (p : Index Γ) {z : Space Γ k}
    (hz : differential g z = 0) :
    ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1)) • z ∈
      LinearMap.range (differential g) := by
  refine ⟨basisVector Γ k p * z, ?_⟩
  have h : ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1)) • z =
      differential g (basisVector Γ k p * z) + basisVector Γ k p * differential g z :=
    ExteriorAlgebra.smul_eq_wedge_add_contract_ι_single_mul
      (fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2))
      (fun p : Index Γ => ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1))) p z
  rw [hz, mul_zero, add_zero] at h
  exact h.symm

/-- Property. The elements `g_i(v)` act by zero on the homology of `C(Γ)`: the product of such an
element and a cycle is the boundary of the contraction of the cycle with the coordinate form of
the generator `e_{v,i}`. -/
theorem smul_mem_range_differential {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) (p : Index Γ) {z : Space Γ k}
    (hz : differential g z = 0) :
    ofVertex Γ k p.1 (g p.1 p.2) • z ∈ LinearMap.range (differential g) := by
  refine ⟨CliffordAlgebra.contractLeft (LinearMap.proj p) z, ?_⟩
  have h : ofVertex Γ k p.1 (g p.1 p.2) • z =
      differential g (CliffordAlgebra.contractLeft (LinearMap.proj p) z) +
        CliffordAlgebra.contractLeft (LinearMap.proj p) (differential g z) :=
    ExteriorAlgebra.smul_eq_wedge_add_contract_contractLeft_proj
      (fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2))
      (fun p : Index Γ => ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1))) p z
  rw [hz, map_zero, add_zero] at h
  exact h.symm

/-- Link. On the even part of the exterior algebra the differential of `C(Γ)` is the first map of
the Koszul factorization `{α, β}` of `Duplex.exteriorKoszulFactorization`, for `α` with
`α(1) = ∑ g_i(v) e_{v,i}` and the linear form `β` with `β(e_{v,i}) = σ_{i+1}(v)`, and on the odd
part it is the second map. -/
theorem exteriorKoszulFactorization_apply {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) :
    (∀ x : (Duplex.exteriorKoszulFactorization
        (LinearMap.toSpanSingleton (Coefficients Γ k) (Index Γ → Coefficients Γ k)
          fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2))
        (∑ p : Index Γ, ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1)) •
          LinearMap.proj p)).X₀,
      (ExteriorAlgebra.evenOddPart (Coefficients Γ k) (Index Γ → Coefficients Γ k) 1).subtype
          ((Duplex.exteriorKoszulFactorization
            (LinearMap.toSpanSingleton (Coefficients Γ k) (Index Γ → Coefficients Γ k)
              fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2))
            (∑ p : Index Γ, ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1)) •
              LinearMap.proj p)).d₀ x) =
        differential g
          ((ExteriorAlgebra.evenOddPart (Coefficients Γ k) (Index Γ → Coefficients Γ k)
            0).subtype x)) ∧
      ∀ y : (Duplex.exteriorKoszulFactorization
          (LinearMap.toSpanSingleton (Coefficients Γ k) (Index Γ → Coefficients Γ k)
            fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2))
          (∑ p : Index Γ, ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1)) •
            LinearMap.proj p)).X₁,
        (ExteriorAlgebra.evenOddPart (Coefficients Γ k) (Index Γ → Coefficients Γ k) 0).subtype
            ((Duplex.exteriorKoszulFactorization
              (LinearMap.toSpanSingleton (Coefficients Γ k) (Index Γ → Coefficients Γ k)
                fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2))
              (∑ p : Index Γ, ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1)) •
                LinearMap.proj p)).d₁ y) =
          differential g
            ((ExteriorAlgebra.evenOddPart (Coefficients Γ k) (Index Γ → Coefficients Γ k)
              1).subtype y) := by
  have h : LinearMap.toSpanSingleton (Coefficients Γ k) (Index Γ → Coefficients Γ k)
      (fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2)) 1 =
      fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2) := one_smul _ _
  refine ⟨fun x => ?_, fun y => ?_⟩
  · show (LinearMap.mulLeft (Coefficients Γ k) (ExteriorAlgebra.ι (Coefficients Γ k)
      (LinearMap.toSpanSingleton (Coefficients Γ k) (Index Γ → Coefficients Γ k)
        (fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2)) 1)) +
        CliffordAlgebra.contractLeft _ : Space Γ k →ₗ[Coefficients Γ k] Space Γ k)
      ((ExteriorAlgebra.evenOddPart (Coefficients Γ k) (Index Γ → Coefficients Γ k)
        0).subtype x) = _
    rw [h]
    rfl
  · show (LinearMap.mulLeft (Coefficients Γ k) (ExteriorAlgebra.ι (Coefficients Γ k)
      (LinearMap.toSpanSingleton (Coefficients Γ k) (Index Γ → Coefficients Γ k)
        (fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2)) 1)) +
        CliffordAlgebra.contractLeft _ : Space Γ k →ₗ[Coefficients Γ k] Space Γ k)
      ((ExteriorAlgebra.evenOddPart (Coefficients Γ k) (Index Γ → Coefficients Γ k)
        1).subtype y) = _
    rw [h]
    rfl

end Differential

/-! ### The `ℤ`-degree -/

section Degree

/-- The unit of the ring of coefficients has degree zero. -/
theorem one_mem_coefficientsDegree {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] :
    (1 : Coefficients Γ k) ∈ coefficientsDegree Γ k 0 :=
  ⟨1, one_mem_evenGrading_zero _, map_one (toCoefficients Γ k)⟩

/-- Property. Over a nonzero ground ring the unit of the ring of coefficients has degree zero and
no other degree. -/
theorem one_mem_coefficientsDegree_iff {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    [Nontrivial k] (j : ℤ) : (1 : Coefficients Γ k) ∈ coefficientsDegree Γ k j ↔ j = 0 := by
  refine ⟨fun ⟨x, hx, h1⟩ => ?_, fun h => h ▸ one_mem_coefficientsDegree Γ k⟩
  by_contra hj
  obtain ⟨ε, hε⟩ := exists_augmentation Γ k
  have h2 : ε (toCoefficients Γ k x) = 1 := (congrArg ε h1).trans (map_one ε)
  rw [hε, constantCoeff_eq_zero_of_mem_evenGrading _ hj hx] at h2
  exact zero_ne_one h2

/-- Value. In the ring of coefficients of the graph with one loop labelled `1` the variable `x`
of the loop has degree `2`, and over a nonzero ground ring it has no other degree. -/
theorem toCoefficients_unknot_mem_coefficientsDegree_iff (n : ℕ) (h : 0 < 1 ∧ 1 < n)
    (k : Type u) [CommRing k] [Nontrivial k] (v : Σ c, Fin (size (unknot n 1 h) c))
    (x : symmetricRing (unknot n 1 h) k) (hx : x.1 = X v) (j : ℤ) :
    toCoefficients (unknot n 1 h) k x ∈ coefficientsDegree (unknot n 1 h) k j ↔ j = 2 := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h0 : toCoefficients (unknot n 1 h) k (y - x) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 hyx
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
      (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    have h1 := congrArg (fun z : symmetricRing (unknot n 1 h) k =>
      coeff (Finsupp.single v 1) z.1) hc
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, loopRelation_unknot n h k v,
      AddSubgroupClass.coe_sub, hx, coeff_sum, X_pow_eq_monomial, coeff_mul_monomial',
      coeff_sub, coeff_X] at h1
    rw [Finset.sum_eq_zero fun i _ => if_neg fun hle => by
      have := hle v
      simp only [Finsupp.single_eq_same] at this
      have := h.2
      omega] at h1
    have h2 : coeff (Finsupp.single v 1) y.1 ≠ 0 := by
      rw [sub_eq_zero.1 h1.symm]
      exact one_ne_zero
    have h3 := (mem_weightedHomogeneousSubmodule _ _ _ _).1 hy h2
    rw [← h3]
    simp [Finsupp.weight_apply]
  · rintro rfl
    have h1 : IsWeightedHomogeneous (fun _ => (2 : ℤ)) x.1 2 := by
      rw [hx]
      exact isWeightedHomogeneous_X k _ v
    exact ⟨x, (mem_weightedHomogeneousSubmodule _ _ _ _).2 h1, rfl⟩

/-- Property. The degrees of the ring of coefficients add under multiplication. -/
theorem mul_mem_coefficientsDegree {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] {i j : ℤ}
    {r r' : Coefficients Γ k} (hr : r ∈ coefficientsDegree Γ k i)
    (hr' : r' ∈ coefficientsDegree Γ k j) : r * r' ∈ coefficientsDegree Γ k (i + j) := by
  obtain ⟨x, hx, rfl⟩ := hr
  obtain ⟨y, hy, rfl⟩ := hr'
  exact ⟨x * y, (mem_weightedHomogeneousSubmodule _ _ _ _).2
    (((mem_weightedHomogeneousSubmodule _ _ _ _).1 hx).mul
      ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hy)), map_mul (toCoefficients Γ k) x y⟩

/-- Property. The map from the ring of a vertex to the ring of coefficients of `C(Γ)` preserves
the degree, every variable having degree `2`. -/
theorem ofVertex_mem_coefficientsDegree {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (v : Γ.V) {j : ℤ} {x : Γ.vertexRing k v} (hx : x ∈ evenGrading (Γ.vertexRing k v) j) :
    ofVertex Γ k v x ∈ coefficientsDegree Γ k j := by
  obtain ⟨y, hy, hxy⟩ : ∃ y : symmetricRing Γ k,
      y.1 = rename (fun x : Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1) =>
        (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size Γ c))) x.1 ∧
      toCoefficients Γ k y = ofVertex Γ k v x := ⟨_, rfl, rfl⟩
  refine ⟨y, (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_, hxy⟩
  show IsWeightedHomogeneous _ y.1 j
  rw [hy]
  exact isWeightedHomogeneous_rename ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hx)

/-- A product of a coefficient of degree `i` and of generators is an element of `C(Γ)` whose
degree is `i` plus the degrees of the generators. -/
theorem smul_prod_mem_degree {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] {i : ℤ}
    {r : Coefficients Γ k} (hr : r ∈ coefficientsDegree Γ k i) (l : List (Index Γ)) :
    r • (l.map (basisVector Γ k)).prod ∈ degree Γ k (i + (l.map (shift Γ)).sum) := by
  rw [degree]
  exact Submodule.subset_span ⟨l, r, by rwa [add_sub_cancel_right], rfl⟩

/-- Value. The generator `e_{v,i}` of `C(Γ)`, the factors of `C_v` being counted from `i = 0`,
has degree `2i + 1 - n`, and over a nonzero ground ring it has no other degree. -/
theorem basisVector_mem_degree_iff {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    [Nontrivial k] (p : Index Γ) (j : ℤ) :
    basisVector Γ k p ∈ degree Γ k j ↔ j = 2 * (p.2 : ℕ) + 1 - n := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle : degree Γ k j ≤ (coefficientsDegree Γ k (j - shift Γ p)).comap
        ((ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
          CliffordAlgebra.contractLeft (LinearMap.proj p)).restrictScalars k) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, r, hr, rfl⟩
      refine Submodule.mem_comap.2 ?_
      rw [LinearMap.restrictScalars_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        map_smul, map_smul]
      have hl := ExteriorAlgebra.algebraMapInv_contractLeft_proj_prod (R := Coefficients Γ k) p l
      rw [show (l.map fun q => ExteriorAlgebra.ι (Coefficients Γ k) (Pi.single q 1)) =
        l.map (basisVector Γ k) from rfl] at hl
      rw [hl]
      split_ifs with hlp
      · rw [smul_eq_mul, mul_one]
        rw [hlp] at hr
        simpa using hr
      · rw [smul_zero]
        exact zero_mem _
    have h1 := hle h
    have h2 : ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft (LinearMap.proj p)
        (basisVector Γ k p)) = 1 := by
      have h5 := ExteriorAlgebra.algebraMapInv_contractLeft_proj_prod (R := Coefficients Γ k) p [p]
      rw [if_pos rfl, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h5
      exact h5
    have h3 : (1 : Coefficients Γ k) ∈ coefficientsDegree Γ k (j - shift Γ p) := h2 ▸ h1
    have h4 := (one_mem_coefficientsDegree_iff Γ k _).1 h3
    exact sub_eq_zero.1 h4
  · have := smul_prod_mem_degree Γ k (one_mem_coefficientsDegree Γ k) [p]
    rw [h]
    simpa [shift] using this

/-- Property. The degrees of `C(Γ)` add under the exterior product. -/
theorem mul_mem_degree {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] {i j : ℤ}
    {x y : Space Γ k} (hx : x ∈ degree Γ k i) (hy : y ∈ degree Γ k j) :
    x * y ∈ degree Γ k (i + j) := by
  have hle : degree Γ k i ≤ (degree Γ k (i + j)).comap (LinearMap.mulRight k y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, r, hr, rfl⟩
    have hle' : degree Γ k j ≤ (degree Γ k (i + j)).comap
        (LinearMap.mulLeft k (r • (l.map (basisVector Γ k)).prod)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l', r', hr', rfl⟩
      refine Submodule.mem_comap.2 ?_
      rw [LinearMap.mulLeft_apply, smul_mul_smul_comm, ← List.prod_append, ← List.map_append]
      have := smul_prod_mem_degree Γ k (mul_mem_coefficientsDegree Γ k hr hr') (l ++ l')
      rwa [List.map_append, List.sum_append, show i - (l.map (shift Γ)).sum +
        (j - (l'.map (shift Γ)).sum) + ((l.map (shift Γ)).sum + (l'.map (shift Γ)).sum) =
          i + j by ring] at this
    exact hle' hy
  exact hle hx

/-- Property. The degrees of `C(Γ)` add under products of several factors. -/
theorem list_prod_ofFn_mem_degree {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] {m : ℕ}
    (d : Fin m → ℤ) (x : Fin m → Space Γ k) (h : ∀ i, x i ∈ degree Γ k (d i)) :
    (List.ofFn x).prod ∈ degree Γ k (List.ofFn d).sum := by
  induction m with
  | zero =>
    have := smul_prod_mem_degree Γ k (one_mem_coefficientsDegree Γ k) []
    simpa using this
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.sum_cons]
    exact mul_mem_degree Γ k (h 0) (ih _ _ fun i => h i.succ)

/-- Property. The product of a coefficient of degree `i` and of an element of `C(Γ)` of degree
`j` has degree `i + j`. -/
theorem smul_mem_degree {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] {i j : ℤ}
    {r : Coefficients Γ k} (hr : r ∈ coefficientsDegree Γ k i) {x : Space Γ k}
    (hx : x ∈ degree Γ k j) : r • x ∈ degree Γ k (i + j) := by
  have h := mul_mem_degree Γ k (smul_prod_mem_degree Γ k hr []) hx
  simpa using h

/-- Property. The contraction with the coordinate form of the generator `e_{v,i}` lowers the
degree of `C(Γ)` by the degree of `e_{v,i}`. -/
theorem contractLeft_proj_mem_degree {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (p : Index Γ) {j : ℤ} {x : Space Γ k} (hx : x ∈ degree Γ k j) :
    CliffordAlgebra.contractLeft (LinearMap.proj p) x ∈ degree Γ k (j - shift Γ p) := by
  have hprod : ∀ l : List (Index Γ), CliffordAlgebra.contractLeft (LinearMap.proj p)
      (l.map (basisVector Γ k)).prod ∈ degree Γ k ((l.map (shift Γ)).sum - shift Γ p) := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, CliffordAlgebra.contractLeft_one]
      exact zero_mem _
    | cons q l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [basisVector, CliffordAlgebra.contractLeft_ι_mul]
      refine sub_mem ?_ ?_
      · by_cases hqp : q = p
        · have := smul_prod_mem_degree Γ k (one_mem_coefficientsDegree Γ k) l
          rw [hqp]
          simpa using this
        · have h0 : (LinearMap.proj p : (Index Γ → Coefficients Γ k) →ₗ[Coefficients Γ k] _)
              (Pi.single q 1) = 0 := by
            simp [Ne.symm hqp]
          rw [h0, zero_smul]
          exact zero_mem _
      · have h1 := smul_prod_mem_degree Γ k (one_mem_coefficientsDegree Γ k) [q]
        have h2 := mul_mem_degree Γ k h1 ih
        simpa [basisVector, add_sub_assoc] using h2
  have hle : degree Γ k j ≤ (degree Γ k (j - shift Γ p)).comap
      ((CliffordAlgebra.contractLeft (LinearMap.proj p) :
        Space Γ k →ₗ[Coefficients Γ k] Space Γ k).restrictScalars k) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, r, hr, rfl⟩
    refine Submodule.mem_comap.2 ?_
    rw [LinearMap.restrictScalars_apply, map_smul]
    have := smul_mem_degree Γ k hr (hprod l)
    rwa [show j - (l.map (shift Γ)).sum + ((l.map (shift Γ)).sum - shift Γ p) =
      j - shift Γ p by ring] at this
  exact hle hx

/-- Property. For a choice of the `g_i(v)`, the element `g_i(v)` being homogeneous of degree
`2(n - i)` with every variable in degree `2` and the factors of `C_v` counted from `i = 0`, the
differential of `C(Γ)` is homogeneous of degree `n + 1`. -/
theorem differential_mem_degree {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) (hg : IsChoice g) {j : ℤ}
    {x : Space Γ k} (hx : x ∈ degree Γ k j) : differential g x ∈ degree Γ k (j + (n + 1)) := by
  have hd : differential g x =
      ∑ p : Index Γ, ofVertex Γ k p.1 (g p.1 p.2) • (basisVector Γ k p * x) +
        ∑ p : Index Γ, ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1)) •
          CliffordAlgebra.contractLeft (LinearMap.proj p) x := by
    show ExteriorAlgebra.ι _ _ * x + CliffordAlgebra.contractLeft _ x = _
    rw [ExteriorAlgebra.ι_eq_sum_smul_ι_single, Finset.sum_mul, map_sum, LinearMap.sum_apply]
    simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply]
    rfl
  rw [hd]
  refine add_mem (Submodule.sum_mem _ fun p _ => ?_) (Submodule.sum_mem _ fun p _ => ?_)
  · have h1 := smul_prod_mem_degree Γ k (one_mem_coefficientsDegree Γ k) [p]
    have h2 := smul_mem_degree Γ k (ofVertex_mem_coefficientsDegree Γ k p.1 ((hg p.1).1 p.2))
      (mul_mem_degree Γ k h1 hx)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_smul,
      List.sum_cons, List.sum_nil, add_zero, zero_add, shift] at h2
    rwa [show 2 * ((n : ℤ) - (p.2 : ℕ)) + (2 * ((p.2 : ℕ) : ℤ) + 1 - n + j) = j + (n + 1) by
      ring] at h2
  · have hσ : vertexDuplex.sigma Γ k p.1 (p.2 + 1) ∈
        evenGrading (Γ.vertexRing k p.1) (2 * (((p.2 : ℕ) + 1 : ℕ) : ℤ)) :=
      (mem_weightedHomogeneousSubmodule _ _ _ _).2
        (vertexDuplex.isWeightedHomogeneous_sigmaOf k _ _)
    have h2 := smul_mem_degree Γ k (ofVertex_mem_coefficientsDegree Γ k p.1 hσ)
      (contractLeft_proj_mem_degree Γ k p hx)
    rwa [show 2 * (((p.2 : ℕ) + 1 : ℕ) : ℤ) + (j - shift Γ p) = j + (n + 1) by
      simp only [shift]; push_cast; ring] at h2

/-- Value. The unit of `C(Γ)` has degree `0`. -/
theorem one_mem_degree {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] :
    (1 : Space Γ k) ∈ degree Γ k 0 := by
  have h := smul_prod_mem_degree Γ k (one_mem_coefficientsDegree Γ k) []
  simpa using h

/-- Property. For a choice of the `g_i(v)`, the element
`d(1) = ∑ g_i(v) e_{v,i}` of `C(Γ)` is a cycle of odd parity and of degree `n + 1`. -/
theorem differential_one_mem_cycles {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : {g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v // IsChoice g}) :
    differential g.1 1 ∈ cycles g.1 1 (n + 1) := by
  refine ⟨⟨?_, ?_⟩, LinearMap.mem_ker.2 ?_⟩
  · have h := differential_mem_evenOdd Γ k g.1 0 (x := 1) SetLike.GradedOne.one_mem
    rwa [zero_add] at h
  · have h1 : (1 : Space Γ k) ∈ degree Γ k 0 := by
      have h := smul_prod_mem_degree Γ k (one_mem_coefficientsDegree Γ k) []
      simpa using h
    have h := differential_mem_degree Γ k g.1 g.2 h1
    rwa [zero_add] at h
  · exact LinearMap.congr_fun (differential_comp_differential Γ k g.1 g.2) 1

/-- Property. The unit `1` of `C(Γ)`, an element of even parity and of degree `0`, is a cycle
exactly when every `g_i(v)` is zero in the ring of coefficients, as `d(1) = ∑ g_i(v) e_{v,i}`:
the cycles are the elements of a parity and a degree that the differential sends to zero, and
not all the elements of that parity and degree. -/
theorem one_mem_cycles_iff {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) :
    (1 : Space Γ k) ∈ cycles g 0 0 ↔ ∀ p : Index Γ, ofVertex Γ k p.1 (g p.1 p.2) = 0 := by
  have h1 : differential g 1 = ExteriorAlgebra.ι (Coefficients Γ k)
      (fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2)) :=
    ExteriorAlgebra.wedge_add_contract_one _ _
  have h0 : (1 : Space Γ k) ∈ CliffordAlgebra.evenOdd
      (0 : QuadraticForm (Coefficients Γ k) (Index Γ → Coefficients Γ k)) 0 :=
    SetLike.GradedOne.one_mem
  refine ⟨fun h p => ?_, fun h => ⟨⟨h0, one_mem_degree Γ k⟩, LinearMap.mem_ker.2 ?_⟩⟩
  · have h2 : ExteriorAlgebra.ι (Coefficients Γ k)
        (fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2)) = 0 :=
      h1.symm.trans (LinearMap.mem_ker.1 h.2)
    exact congrFun ((ExteriorAlgebra.ι_inj (Coefficients Γ k) _ _).1
      (h2.trans (map_zero _).symm)) p
  · rw [h1, show (fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2)) = 0 from funext h, map_zero]

end Degree

/-! ### Independence of the choice -/

section Choice

/-- Property. Over a ring that contains the rational numbers the homology `H(Γ)` does not depend
on the choice of the sequences `g_i(v)`: two choices give isomorphic homology in every
`ℤ/2`-degree and every `ℤ`-degree. -/
theorem nonempty_linearEquiv_of_isChoice {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    [Algebra ℚ k]
    (g g' : {g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v // IsChoice g})
    (e : ZMod 2) (j : ℤ) :
    Nonempty (gradedHomology Γ k g e j ≃ₗ[k] gradedHomology Γ k g' e j) := by
  classical
  -- the difference of the two choices at a vertex is a skew combination of the `σ_i`
  have hc : ∀ v, ∃ b : Fin (vertexDuplex.length Γ v) → Fin (vertexDuplex.length Γ v) →
      Γ.vertexRing k v, (∀ i j, b j i = -b i j) ∧
      (∀ i j : Fin (vertexDuplex.length Γ v), b i j ∈ evenGrading (Γ.vertexRing k v)
        (2 * ((n : ℤ) - 1 - (i : ℕ) - (j : ℕ)))) ∧
      ∀ i, g'.1 v i - g.1 v i = ∑ j, (b i j + b i j) * vertexDuplex.sigma Γ k v (j + 1) :=
    fun v => by
      obtain ⟨a, ha1, ha2, ha3⟩ := vertexDuplex.exists_skew_of_sum_mul_sigma Γ k v
        (fun i => g'.1 v i - g.1 v i)
        (by simp only [sub_mul, Finset.sum_sub_distrib]
            rw [(g'.2 v).2, (g.2 v).2, sub_self])
        (fun i => sub_mem ((g'.2 v).1 i) ((g.2 v).1 i))
      have h2 : algebraMap ℚ k 2⁻¹ + algebraMap ℚ k 2⁻¹ = 1 := by
        rw [← map_add, ← map_one (algebraMap ℚ k)]
        norm_num
      refine ⟨fun i j => algebraMap ℚ k 2⁻¹ • a i j, fun i j => ?_, fun i j => ?_, fun i => ?_⟩
      · show _ • a j i = -(_ • a i j)
        rw [ha1, smul_neg]
      · exact Submodule.smul_mem _ _ (ha2 i j)
      · rw [ha3]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_smul, h2, one_smul]
  choose b hb1 hb2 hb3 using hc
  -- the even elements of degree zero of `C(Γ)` form a submonoid
  let S : Submonoid (Space Γ k) :=
    { carrier := {x | x ∈ CliffordAlgebra.evenOdd
        (0 : QuadraticForm (Coefficients Γ k) (Index Γ → Coefficients Γ k)) 0 ∧ x ∈ degree Γ k 0}
      mul_mem' := fun {x y} hx hy => ⟨by
        have h := CliffordAlgebra.evenOdd_mul_le
          (0 : QuadraticForm (Coefficients Γ k) (Index Γ → Coefficients Γ k)) 0 0
          (Submodule.mul_mem_mul hx.1 hy.1)
        rwa [add_zero] at h, by
        have h := mul_mem_degree Γ k hx.2 hy.2
        rwa [add_zero] at h⟩
      one_mem' := ⟨SetLike.GradedOne.one_mem, by
        have h := smul_prod_mem_degree Γ k (one_mem_coefficientsDegree Γ k) []
        simpa using h⟩ }
  -- the changes `g ↦ g + b (σ_i e_j - σ_j e_i)` that lead from the one choice to the other
  set s : Index Γ → Coefficients Γ k := fun p =>
    ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1)) with hs
  let m : (Σ v : Γ.V, Fin (vertexDuplex.length Γ v) × Fin (vertexDuplex.length Γ v)) →
      Index Γ × Index Γ × Coefficients Γ k := fun t =>
    (⟨t.1, t.2.1⟩, ⟨t.1, t.2.2⟩, ofVertex Γ k t.1 (b t.1 t.2.2 t.2.1))
  have hl : ∀ t ∈ (Finset.univ : Finset (Σ v : Γ.V,
      Fin (vertexDuplex.length Γ v) × Fin (vertexDuplex.length Γ v))).toList.map m,
      1 + t.2.2 • (ExteriorAlgebra.ι (Coefficients Γ k) (Pi.single t.1 (1 : Coefficients Γ k)) *
        ExteriorAlgebra.ι (Coefficients Γ k) (Pi.single t.2.1 (1 : Coefficients Γ k))) ∈ S ∧
      1 - t.2.2 • (ExteriorAlgebra.ι (Coefficients Γ k) (Pi.single t.1 (1 : Coefficients Γ k)) *
        ExteriorAlgebra.ι (Coefficients Γ k) (Pi.single t.2.1 (1 : Coefficients Γ k))) ∈ S := by
    intro t ht
    obtain ⟨⟨v, i, i'⟩, -, rfl⟩ := List.mem_map.1 ht
    have h1 : ofVertex Γ k v (b v i' i) • (basisVector Γ k ⟨v, i⟩ * basisVector Γ k ⟨v, i'⟩) ∈
        CliffordAlgebra.evenOdd
          (0 : QuadraticForm (Coefficients Γ k) (Index Γ → Coefficients Γ k)) 0 :=
      Submodule.smul_mem _ _ (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _)
    have h2 : ofVertex Γ k v (b v i' i) • (basisVector Γ k ⟨v, i⟩ * basisVector Γ k ⟨v, i'⟩) ∈
        degree Γ k 0 := by
      have h := smul_prod_mem_degree Γ k (ofVertex_mem_coefficientsDegree Γ k v (hb2 v i' i))
        [⟨v, i⟩, ⟨v, i'⟩]
      have h0 : 2 * ((n : ℤ) - 1 - (i' : ℕ) - (i : ℕ)) +
          ([(⟨v, i⟩ : Index Γ), ⟨v, i'⟩].map (shift Γ)).sum = 0 := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shift]
        ring
      rw [h0] at h
      simpa using h
    exact ⟨⟨add_mem (one_mem S).1 h1, add_mem (one_mem S).2 h2⟩,
      ⟨sub_mem (one_mem S).1 h1, sub_mem (one_mem S).2 h2⟩⟩
  obtain ⟨w, hw, w', hw', hww', hw'w, hconj⟩ := ExteriorAlgebra.exists_mul_wedge_add_contract s S
    _ hl (fun p : Index Γ => ofVertex Γ k p.1 (g.1 p.1 p.2))
  have hsum : ((fun p : Index Γ => ofVertex Γ k p.1 (g.1 p.1 p.2)) +
      (((Finset.univ : Finset (Σ v : Γ.V, Fin (vertexDuplex.length Γ v) ×
        Fin (vertexDuplex.length Γ v))).toList.map m).map fun t : Index Γ × Index Γ ×
          Coefficients Γ k => t.2.2 • (s t.1 • Pi.single t.2.1 (1 : Coefficients Γ k) -
            s t.2.1 • Pi.single t.1 (1 : Coefficients Γ k))).sum) =
      fun p : Index Γ => ofVertex Γ k p.1 (g'.1 p.1 p.2) := by
    rw [List.map_map, Finset.sum_map_toList]
    funext ⟨v, i⟩
    rw [Pi.add_apply, Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single v]
    · have key : ∀ x : Fin (vertexDuplex.length Γ v) × Fin (vertexDuplex.length Γ v),
          ((fun t : Index Γ × Index Γ × Coefficients Γ k =>
            (t.2.2 • (s t.1 • Pi.single t.2.1 (1 : Coefficients Γ k) -
              s t.2.1 • Pi.single t.1 (1 : Coefficients Γ k)) : Index Γ → Coefficients Γ k)) ∘ m)
            ⟨v, x⟩ ⟨v, i⟩ =
          (if i = x.2 then ofVertex Γ k v (b v x.2 x.1) * s ⟨v, x.1⟩ else 0) -
            (if i = x.1 then ofVertex Γ k v (b v x.2 x.1) * s ⟨v, x.2⟩ else 0) := fun x => by
        simp only [Function.comp_apply, m, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
          Sigma.mk.injEq, heq_eq_eq, true_and, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_congr rfl fun x _ => key x, Finset.sum_sub_distrib, Fintype.sum_prod_type,
        Fintype.sum_prod_type_right]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have h3 := congrArg (ofVertex Γ k v) (hb3 v i)
      rw [map_sub, map_sum] at h3
      rw [add_comm, ← eq_sub_iff_add_eq, h3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hb1 v i x, map_neg, neg_mul, sub_neg_eq_add, map_mul, map_add, add_mul]
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [Function.comp_apply, m, Pi.smul_apply, Pi.sub_apply]
      rw [Pi.single_eq_of_ne fun h => hv' (congrArg Sigma.fst h).symm,
        Pi.single_eq_of_ne fun h => hv' (congrArg Sigma.fst h).symm, smul_zero, smul_zero,
        sub_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ v) h
  rw [hsum] at hconj
  -- the multiplication with the invertible element `w` conjugates the two differentials
  have hmul : ∀ y ∈ S, ∀ x ∈ (CliffordAlgebra.evenOdd
      (0 : QuadraticForm (Coefficients Γ k) (Index Γ → Coefficients Γ k)) e).restrictScalars k ⊓
        degree Γ k j, y * x ∈ (CliffordAlgebra.evenOdd
      (0 : QuadraticForm (Coefficients Γ k) (Index Γ → Coefficients Γ k)) e).restrictScalars k ⊓
        degree Γ k j := fun y hy x hx => ⟨by
      have h := CliffordAlgebra.evenOdd_mul_le
        (0 : QuadraticForm (Coefficients Γ k) (Index Γ → Coefficients Γ k)) 0 e
        (Submodule.mul_mem_mul hy.1 hx.1)
      rwa [zero_add] at h, by
      have h := mul_mem_degree Γ k hy.2 hx.2
      rwa [zero_add] at h⟩
  let Φ : Space Γ k ≃ₗ[k] Space Γ k := LinearEquiv.ofLinearMap (LinearMap.mulLeft k w)
    (LinearMap.mulLeft k w')
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc,
        hww', one_mul, LinearMap.id_apply])
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc,
        hw'w, one_mul, LinearMap.id_apply])
  have hA : ((CliffordAlgebra.evenOdd
      (0 : QuadraticForm (Coefficients Γ k) (Index Γ → Coefficients Γ k)) e).restrictScalars k ⊓
        degree Γ k j).map (Φ : Space Γ k →ₗ[k] Space Γ k) = (CliffordAlgebra.evenOdd
      (0 : QuadraticForm (Coefficients Γ k) (Index Γ → Coefficients Γ k)) e).restrictScalars k ⊓
        degree Γ k j := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hmul w hw x hx
    · refine ⟨w' * x, hmul w' hw' x hx, ?_⟩
      show w * (w' * x) = x
      rw [← mul_assoc, hww', one_mul]
  obtain ⟨E⟩ := LinearEquiv.nonempty_quotient_ker_range_of_conj _ (differential g.1)
    (differential g'.1) Φ hA hconj
  exact ⟨E.symm⟩

end Choice

/-! ### Graphs without vertices -/

section Loops

/-- Property. In a graph without vertices the differential of `C(Γ)` is zero. -/
theorem differential_eq_zero_of_isEmpty {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    [IsEmpty Γ.V] (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) :
    differential g = 0 := by
  have h1 : (fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2)) = 0 := Subsingleton.elim _ _
  refine LinearMap.ext fun x => ?_
  show ExteriorAlgebra.ι _ _ * x + CliffordAlgebra.contractLeft _ x = 0
  rw [h1, map_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty, map_zero,
    LinearMap.zero_apply, add_zero]

/-- In a graph without vertices every element of degree `j` of `C(Γ)` is a coefficient of
degree `j`. -/
theorem degree_eq_map_of_isEmpty {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    [IsEmpty Γ.V] (j : ℤ) :
    degree Γ k j = (coefficientsDegree Γ k j).map
      ((Algebra.linearMap (Coefficients Γ k) (Space Γ k)).restrictScalars k) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨l, r, hr, rfl⟩
    have hl : l = [] := Subsingleton.elim _ _
    subst hl
    refine ⟨r, by simpa using hr, ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]
  · rintro _ ⟨r, hr, rfl⟩
    have := smul_prod_mem_degree Γ k (i := j) (r := r) hr []
    simpa [Algebra.algebraMap_eq_smul_one] using this

/-- Non-example. In a graph without vertices the homology `H(Γ)` is zero in the odd
`ℤ/2`-degree. -/
theorem subsingleton_of_isEmpty {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] [IsEmpty Γ.V]
    (g : {g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v // IsChoice g}) (j : ℤ) :
    Subsingleton (gradedHomology Γ k g 1 j) := by
  have hc : cycles g.1 1 j = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h1 : x ∈ CliffordAlgebra.evenOdd 0 1 := hx.1.1
    have h0 : x ∈ CliffordAlgebra.evenOdd 0 0 := by
      have h2 := hx.1.2
      rw [degree_eq_map_of_isEmpty] at h2
      obtain ⟨r, -, rfl⟩ := h2
      exact SetLike.algebraMap_mem_graded _ r
    exact (Submodule.disjoint_def.1 (CliffordAlgebra.evenOdd_isCompl _).disjoint) x h0 h1
  have hs : Subsingleton ↥(cycles g.1 1 j) := by
    rw [hc]
    infer_instance
  exact Function.Surjective.subsingleton (Submodule.mkQ_surjective _)

/-- Value. In a graph without vertices the homology `H(Γ)` in the even `ℤ/2`-degree and the
`ℤ`-degree `j` is the part of degree `j` of the ring of coefficients: the tensor product of the
rings `H*(Gr(i, n))` of the loops, every variable having degree `2`. -/
theorem nonempty_linearEquiv_of_isEmpty {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]
    [IsEmpty Γ.V]
    (g : {g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v // IsChoice g}) (j : ℤ) :
    Nonempty (coefficientsDegree Γ k j ≃ₗ[k] gradedHomology Γ k g 0 j) := by
  have hd := differential_eq_zero_of_isEmpty Γ k g.1
  have hc : cycles g.1 0 j = (coefficientsDegree Γ k j).map
      ((Algebra.linearMap (Coefficients Γ k) (Space Γ k)).restrictScalars k) := by
    refine le_antisymm (fun x hx => ?_) fun x hx => ?_
    · rw [← degree_eq_map_of_isEmpty]
      exact hx.1.2
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · obtain ⟨r, -, rfl⟩ := hx
        exact SetLike.algebraMap_mem_graded _ r
      · rwa [degree_eq_map_of_isEmpty]
      · rw [hd]
        exact LinearMap.mem_ker.2 rfl
  have hb : boundaries g.1 0 j = ⊥ := by
    rw [boundaries, hd, LinearMap.range_zero, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.2 (Submodule.injective_subtype _)
  have hinj : Function.Injective
      ((Algebra.linearMap (Coefficients Γ k) (Space Γ k)).restrictScalars k) :=
    ExteriorAlgebra.algebraMap_leftInverse (Index Γ → Coefficients Γ k) |>.injective
  exact ⟨(Submodule.equivMapOfInjective _ hinj (coefficientsDegree Γ k j)).trans <|
    (LinearEquiv.ofEq _ _ hc.symm).trans <|
      (Submodule.quotEquivOfEqBot _ hb).symm⟩

end Loops

/-! ### The theta graph -/

section Theta

open MOYGraphSanity (theta)

/-- In the theta graph every edge has one dart at each of the two vertices, so the variables of
the ring of either vertex are the variables of the graph. -/
theorem bijective_theta (v : theta.V) :
    Function.Bijective fun x : Σ d : theta.DartsAt v, Fin (theta.label d.1.1) =>
      (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size theta c)) := by
  have h1 : ∀ v : theta.V, ∀ d d' : theta.DartsAt v, d.1.1 = d'.1.1 → d = d' := by decide
  have h2 : ∀ v : theta.V, ∀ e : theta.E, ∃ d : theta.DartsAt v, d.1.1 = e := by decide
  refine ⟨?_, ?_⟩
  · rintro ⟨d, j⟩ ⟨d', j'⟩ h
    have hd : d = d' := h1 v d d' (Sum.inl.inj (congrArg Sigma.fst h))
    subst hd
    exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  · rintro ⟨e | o, j⟩
    · obtain ⟨d, rfl⟩ := h2 v e
      exact ⟨⟨d, j⟩, rfl⟩
    · exact o.elim

/-- Example. The homology of the theta graph for `sl₄`, whose edges labelled `1, 1, 2` run from
one vertex `s` to the other vertex `t`, is not zero in the `ℤ/2`-degree `0` and the `ℤ`-degree
`0`. Take for `g_i` at both vertices the signed power sums `(-1)^i p_{4-i}` of the four variables,
a choice by Newton's identities. Then the product of the four vectors `e_{s,i} + e_{t,i}`, of even
parity and of degree `(-3) + (-1) + 1 + 3 = 0`, is a cycle, as `g_i(s) = g_i(t)` and
`σ_i(s) = -σ_i(t)` in the ring of the graph, and it is not a boundary: contracting a boundary with
the coordinate forms of the `e_{s,i}` gives a polynomial without constant coefficient. -/
theorem exists_ne_zero_theta (k : Type) [CommRing k] [Nontrivial k] :
    ∃ (g : {g : ∀ v, Fin (vertexDuplex.length theta v) → theta.vertexRing k v // IsChoice g})
      (z : gradedHomology theta k g 0 0), z ≠ 0 := by
  have hv : ∀ v : theta.V, theta.inDegree v = 0 ∨ theta.inDegree v = 3 := by decide
  have hlen : ∀ v, vertexDuplex.length theta v = 4 := fun v =>
    vertexDuplex.length_of_inDegree theta v (by decide) (hv v)
  choose g hg1 hg2 using fun v =>
    vertexDuplex.exists_sum_eq_of_inDegree (k := k) theta v (hv v) (hlen v)
  let e : Fin 2 × Fin 4 ≃ Index theta :=
    (Equiv.sigmaEquivProd (Fin 2) (Fin 4)).symm.trans
      (Equiv.sigmaCongrRight fun v => finCongr (hlen v).symm)
  set a : Index theta → Coefficients theta k := fun p => ofVertex theta k p.1 (g p.1 p.2)
    with ha
  set s : Index theta → Coefficients theta k := fun p =>
    ofVertex theta k p.1 (vertexDuplex.sigma theta k p.1 (p.2 + 1)) with hs
  have hren : ∀ (v : theta.V) (m : ℕ),
      rename (fun x : Σ d : theta.DartsAt v, Fin (theta.label d.1.1) =>
        (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size theta c))) (psum _ k m) = psum _ k m :=
    fun v m => rename_psum _ k m (Equiv.ofBijective _ (bijective_theta v))
  have hren' : ∀ (v : theta.V) (m : ℕ),
      rename (fun x : Σ d : theta.DartsAt v, Fin (theta.label d.1.1) =>
        (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size theta c))) (esymm _ k m) = esymm _ k m :=
    fun v m => rename_esymm _ k m (Equiv.ofBijective _ (bijective_theta v))
  have hp : ∀ (v w : theta.V) (i : Fin (vertexDuplex.length theta v))
      (j : Fin (vertexDuplex.length theta w)), (i : ℕ) = j →
      ofVertex theta k v (g v i) = ofVertex theta k w (g w j) := fun v w i j hij => by
    refine ofVertex_eq_ofVertex theta k ?_
    rw [hg1, hg1, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      hren, hren, hij]
  have hσ : ∀ v w : theta.V, theta.inDegree v = 0 → theta.inDegree w = 3 → ∀ m : ℕ,
      ofVertex theta k v (vertexDuplex.sigma theta k v (m + 1)) +
        ofVertex theta k w (vertexDuplex.sigma theta k w (m + 1)) = 0 := fun v w h0 h3 m => by
    refine ofVertex_add_ofVertex theta k ?_
    rw [(vertexDuplex.potential_sigma_of_source theta v h0 m).2,
      (vertexDuplex.potential_sigma_of_sink theta w h3 m).2, map_neg, hren', hren',
      add_neg_cancel]
  have ha' : ∀ i : Fin 4, a (e (0, i)) = a (e (1, i)) := fun i => hp _ _ _ _ rfl
  have hs' : ∀ i : Fin 4, s (e (0, i)) + s (e (1, i)) = 0 := fun i =>
    hσ _ _ MOYGraphSanity.theta_inDegree.1 MOYGraphSanity.theta_inDegree.2 _
  obtain ⟨ε, hε⟩ := exists_augmentation theta k
  have hεa : ∀ q, ε.toRingHom (a q) = 0 := fun q => by
    have hq : 4 - (q.2 : ℕ) ≠ 0 := by
      have h1 := q.2.2
      have h2 := hlen q.1
      omega
    refine (augmentation_ofVertex theta k ε hε q.1 _).trans ?_
    rw [hg1, map_mul]
    simp [psum, hq]
  have hεs : ∀ q, ε.toRingHom (s q) = 0 := fun q => by
    refine (augmentation_ofVertex theta k ε hε q.1 _).trans ?_
    exact constantCoeff_eq_zero_of_mem_evenGrading (theta.vertexRing k q.1)
      (j := 2 * (((q.2 : ℕ) + 1 : ℕ) : ℤ)) (by positivity)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2
        (vertexDuplex.isWeightedHomogeneous_sigmaOf k _ _))
  set ω : Space theta k := (List.ofFn fun i : Fin 4 => ExteriorAlgebra.ι (Coefficients theta k)
    (Pi.single (e (0, i)) (1 : Coefficients theta k) + Pi.single (e (1, i)) 1)).prod with hω
  have hD : differential g ω = 0 := ExteriorAlgebra.wedge_add_contract_prod_ofFn a s e ha' hs'
  have hpar : ω ∈ CliffordAlgebra.evenOdd 0 0 :=
    SetLike.list_prod_ofFn_mem_graded (fun _ : Fin 4 => (1 : ZMod 2)) _ fun i =>
      CliffordAlgebra.ι_mem_evenOdd_one _ _
  have hb : ∀ (v : Fin 2) (i : Fin 4),
      basisVector theta k (e (v, i)) ∈ degree theta k (2 * (i : ℕ) + 1 - 4) :=
    fun v i => (basisVector_mem_degree_iff theta k (e (v, i)) _).2 rfl
  have hdeg : ω ∈ degree theta k 0 := by
    have h := list_prod_ofFn_mem_degree theta k (fun i : Fin 4 => 2 * ((i : ℕ) : ℤ) + 1 - 4)
      (fun i : Fin 4 => ExteriorAlgebra.ι (Coefficients theta k)
        (Pi.single (e (0, i)) (1 : Coefficients theta k) + Pi.single (e (1, i)) 1)) fun i => by
      rw [map_add]
      exact add_mem (hb 0 i) (hb 1 i)
    have hsum : (List.ofFn fun i : Fin 4 => 2 * ((i : ℕ) : ℤ) + 1 - 4).sum = 0 := by
      simp [List.ofFn_succ]
    rwa [hsum] at h
  have hmem : ω ∈ cycles g 0 0 := ⟨⟨hpar, hdeg⟩, LinearMap.mem_ker.2 hD⟩
  have hhom : ∀ (v : theta.V) (i : Fin (vertexDuplex.length theta v)),
      g v i ∈ evenGrading (theta.vertexRing k v) (2 * (((4 : ℕ) : ℤ) - (i : ℕ))) := fun v i => by
    have hi : (i : ℕ) ≤ 4 := by
      have h1 := i.2
      have h2 := hlen v
      omega
    have h := ((isWeightedHomogeneous_one k (fun _ => (2 : ℤ))).neg.pow (i : ℕ)).mul
      (isWeightedHomogeneous_psum (Σ d : theta.DartsAt v, Fin (theta.label d.1.1)) k (4 - i))
    rw [smul_zero, zero_add, Nat.cast_sub hi] at h
    refine (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_
    show IsWeightedHomogeneous _ (g v i).1 _
    rw [hg1]
    exact h
  refine ⟨⟨g, fun v => ⟨hhom v, hg2 v⟩⟩, Submodule.Quotient.mk ⟨ω, hmem⟩, fun hz => ?_⟩
  rw [Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨x, hx⟩ := Submodule.mem_comap.1 hz
  exact ExteriorAlgebra.wedge_add_contract_ne_prod_ofFn a s e ε.toRingHom hεa hεs x hx

end Theta

/-! ### The digon graph -/

section Digon

/-- Non-example. In the complex of the digon graph for `sl₄` the unit `1` is not a cycle, for any
choice of the `g_i(v)`: the potential of the vertex `t` is not zero, so that some `g_i(t)` is
not zero. -/
theorem one_notMem_cycles_digon (k : Type) [CommRing k] [Nontrivial k]
    (g : {g : ∀ v, Fin (vertexDuplex.length (digon 4 (Nat.le_succ 3)) v) →
        (digon 4 (Nat.le_succ 3)).vertexRing k v // IsChoice g}) :
    (1 : Space (digon 4 (Nat.le_succ 3)) k) ∉ cycles g.1 0 0 := by
  intro hmem
  have h1 := (one_mem_cycles_iff (digon 4 (Nat.le_succ 3)) k g.1).1 hmem
  have hinj : Function.Injective fun x : Σ d : (digon 4 (Nat.le_succ 3)).DartsAt (0 : Fin 2),
      Fin ((digon 4 (Nat.le_succ 3)).label d.1.1) =>
      (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size (digon 4 (Nat.le_succ 3)) c)) := by
    have hd : ∀ d d' : (digon 4 (Nat.le_succ 3)).DartsAt (0 : Fin 2), d.1.1 = d'.1.1 → d = d' := by
      decide
    rintro ⟨d, j⟩ ⟨d', j'⟩ h
    have hdd : d = d' := hd d d' (Sum.inl.inj (congrArg Sigma.fst h))
    subst hdd
    exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  have h3 : ∀ i, g.1 (0 : Fin 2) i = 0 := fun i => by
    have h4 : ofVertex (digon 4 (Nat.le_succ 3)) k (0 : Fin 2) (g.1 (0 : Fin 2) i) = 0 :=
      h1 ⟨(0 : Fin 2), i⟩
    have : IsEmpty (digon 4 (Nat.le_succ 3)).O := inferInstanceAs (IsEmpty Empty)
    have h5 := toCoefficients_injective_of_isEmpty (digon 4 (Nat.le_succ 3)) k
      (h4.trans (map_zero _).symm)
    have h6 : rename (fun x : Σ d : (digon 4 (Nat.le_succ 3)).DartsAt (0 : Fin 2),
        Fin ((digon 4 (Nat.le_succ 3)).label d.1.1) =>
          (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size (digon 4 (Nat.le_succ 3)) c)))
        (g.1 (0 : Fin 2) i).1 = 0 := congrArg Subtype.val h5
    exact Subtype.ext (rename_injective _ hinj (h6.trans (map_zero _).symm))
  have h7 := (g.2 (0 : Fin 2)).2
  rw [Finset.sum_congr rfl fun i _ => by rw [h3 i, zero_mul], Finset.sum_const_zero] at h7
  exact vertexDuplex.potentialOf_ne_zero k
    (vertexDuplex.isOut (digon 4 (Nat.le_succ 3)) (0 : Fin 2)) (Nat.succ_ne_zero 4)
    ⟨⟨((0 : Fin 3), false), by decide⟩, ⟨0, by decide⟩⟩ (congrArg Subtype.val h7).symm

/-- Non-example. In the complex of the digon graph for `sl₄`, whose wide edge labelled `2` runs
from the vertex `t` to the vertex `u` and whose two thin edges run back, the element
`d(1) = ∑ g_i(v) e_{v,i}`, a cycle of odd parity and of degree `5`, is not zero, as the potential
of the vertex `t` is not zero, and its class in `H(Γ)` is zero: the homology is the quotient of
the cycles by the boundaries, and not the module of the cycles. -/
theorem exists_ne_zero_mk_eq_zero_digon (k : Type) [CommRing k] [Nontrivial k] :
    ∃ (g : {g : ∀ v, Fin (vertexDuplex.length (digon 4 (Nat.le_succ 3)) v) →
        (digon 4 (Nat.le_succ 3)).vertexRing k v // IsChoice g})
      (z : cycles g.1 1 5), (z : Space (digon 4 (Nat.le_succ 3)) k) ≠ 0 ∧
        (Submodule.Quotient.mk z : gradedHomology (digon 4 (Nat.le_succ 3)) k g 1 5) = 0 := by
  obtain ⟨g₀, hg₀⟩ := exists_isChoice (digon 4 (Nat.le_succ 3)) k (by decide)
  have hmem : differential g₀ 1 ∈ cycles g₀ 1 5 := by
    have h := differential_one_mem_cycles (digon 4 (Nat.le_succ 3)) k ⟨g₀, hg₀⟩
    have e : ((4 : ℕ) : ℤ) + 1 = 5 := by norm_num
    rwa [e] at h
  refine ⟨⟨g₀, hg₀⟩, ⟨differential g₀ 1, hmem⟩, fun h0 => ?_,
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2 ⟨1, rfl⟩)⟩
  have h1 : (1 : Space (digon 4 (Nat.le_succ 3)) k) ∈ CliffordAlgebra.evenOdd
      (0 : QuadraticForm (Coefficients (digon 4 (Nat.le_succ 3)) k)
        (Index (digon 4 (Nat.le_succ 3)) → Coefficients (digon 4 (Nat.le_succ 3)) k)) 0 :=
    SetLike.GradedOne.one_mem
  exact one_notMem_cycles_digon k ⟨g₀, hg₀⟩
    ⟨⟨h1, one_mem_degree (digon 4 (Nat.le_succ 3)) k⟩, LinearMap.mem_ker.2 h0⟩

end Digon

end gradedHomology

end MOYGraph
