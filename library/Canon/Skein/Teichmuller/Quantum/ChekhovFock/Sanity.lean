/-
Tests of `CombinatorialTriangulation.centralElement`, the element `H_v` of the Chekhov–Fock algebra
attached to a vertex of a triangulation.
-/
import Canon.Skein.Teichmuller.Quantum.ChekhovFock
import Canon.Skein.Teichmuller.Quantum.ChekhovFock.Widening.FurtherChecks
import Canon.Skein.QuantumTorus.Based

/-!
# Tests of the central element of a vertex

For a vertex `v` of a triangulation `λ` with edges `e₁, …, eₙ` the element `H_v` of the
Chekhov–Fock algebra `T^ω(λ)` is the Weyl ordering of `Z₁^{k₁} ⋯ Zₙ^{kₙ}`, where `k_i ∈ {0, 1, 2}`
counts the ends of `e_i` at `v`.

* `ChekhovFockSanity.centralElement_eq_weylOrder`,
  `ChekhovFockSanity.centralElement_eq_smul_prod`: the formula
  `H_v = ω^{-Σ_{i<j} k_i k_j σ_ij} Z₁^{k₁} ⋯ Zₙ^{kₙ}` for every numbering of the edges;
  `ChekhovFockSanity.monomial_mul_comm` is the relation `Z_a Z_b = ω^{2σ(a,b)} Z_b Z_a`.
* `ChekhovFockSanity.centralElement_exponents`: the exponents lie in `{0, 1, 2}` and add up to `2`
  over the vertices.
* `ChekhovFockSanity.centralElement_mem_balanced`: `H_v` lies in the balanced subalgebra.
* `ChekhovFockSanity.centralElement_mem_center`: on a closed surface `H_v` is central.
* `ChekhovFockSanity.centralElement_injective`: distinct vertices have distinct elements.
* `ChekhovFockSanity.centralElement_torus`: the one-vertex triangulation of the torus, where
  `H_v = [Z₁² Z₂² Z₃²]`.
* `ChekhovFockSanity.centralElement_tetra`, `ChekhovFockSanity.centralElement_tetra_eq_mul`: the
  boundary of a tetrahedron, where `H_v = ω⁻¹ Z₀₁ Z₀₂ Z₀₃` for the three edges at `v`.
* `ChekhovFockSanity.centralElement_triangle`,
  `ChekhovFockSanity.centralElement_triangle_not_mem_center`: a single triangle, whose `H_v` is
  not central.
-/

namespace ChekhovFockSanity

open CombinatorialTriangulation LinearMap.BilinForm ChekhovFockFurtherChecks

section Helpers

variable (Δ : CombinatorialTriangulation) (R : Type*) [CommRing R]

/-- The Weil–Petersson form is alternating. -/
theorem weilPetersson_swap (x y : Δ.Edge → ℤ) : Δ.weilPetersson y x = -Δ.weilPetersson x y := by
  simp only [CombinatorialTriangulation.weilPetersson, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.proj_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The Weil–Petersson form in terms of sides. -/
theorem weilPetersson_apply (x y : Δ.Edge → ℤ) :
    Δ.weilPetersson x y = ∑ T, ∑ i : Fin 3,
      (x (Δ.side T i) * y (Δ.side T (i + 1)) - x (Δ.side T (i + 1)) * y (Δ.side T i)) := by
  simp only [CombinatorialTriangulation.weilPetersson, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.proj_apply]

open Classical in
/-- The pairing of the vector of endpoint counts at `v` with any vector, as a sum over the
sides of the faces: a side from the corner `p` to the next corner contributes its coefficient times
`[p is at v] - [the next corner is at v]`. -/
theorem weilPetersson_endpointCount (v : Δ.Vertex) (y : Δ.Edge → ℤ) :
    Δ.weilPetersson (fun e => (Δ.endpointCount v e : ℤ)) y =
      ∑ p : Δ.Face × Fin 3, y (Δ.side p.1 p.2) *
        ((if Δ.vertex p = v then 1 else 0) - if Δ.vertex (p.1, p.2 + 1) = v then 1 else 0) := by
  rw [weilPetersson_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h0 := endpointCount_eq Δ (v := v) (rfl : Δ.side T 0 = _)
  have h1 := endpointCount_eq Δ (v := v) (rfl : Δ.side T 1 = _)
  have h2 := endpointCount_eq Δ (v := v) (rfl : Δ.side T 2 = _)
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e12 : (1 : Fin 3) + 1 = 2 := rfl
  have e20 : (2 : Fin 3) + 1 = 0 := rfl
  simp only [Fin.sum_univ_three, e01, e12, e20] at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  push_cast
  ring

open Classical in
/-- On a triangulation without boundary edges the vector of endpoint counts at a vertex
lies in the kernel of the Weil–Petersson form. -/
theorem weilPetersson_endpointCount_eq_zero
    (hΔ : ∀ e, Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2) (v : Δ.Vertex)
    (y : Δ.Edge → ℤ) : Δ.weilPetersson (fun e => (Δ.endpointCount v e : ℤ)) y = 0 := by
  rw [weilPetersson_endpointCount,
    ← Finset.sum_fiberwise Finset.univ (fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2)]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hc : (Finset.univ.filter fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e).card = 2 := by
    rw [← hΔ e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨p, p', hne, hpp⟩ := Finset.card_eq_two.1 hc
  have hm : ∀ r ∈ ({p, p'} : Finset (Δ.Face × Fin 3)), Δ.side r.1 r.2 = e := fun r hr => by
    rw [← hpp] at hr
    exact (Finset.mem_filter.1 hr).2
  have hp : Δ.side p.1 p.2 = e := hm p (Finset.mem_insert_self p _)
  have hp' : Δ.side p'.1 p'.2 = e :=
    hm p' (Finset.mem_insert_of_mem (Finset.mem_singleton_self p'))
  obtain ⟨g₁, g₂⟩ := vertex_glue Δ (f := p.1) (g := p'.1) (i := p.2) (j := p'.2) hne
    (hp.trans hp'.symm)
  rw [hpp, Finset.sum_pair hne, hp, hp']
  have g₁' : Δ.vertex p = Δ.vertex (p'.1, p'.2 + 1) := g₁
  have g₂' : Δ.vertex (p.1, p.2 + 1) = Δ.vertex p' := g₂
  rw [g₁', g₂']
  ring

variable {E : Type*} [AddCommGroup E]

/-- The preferred base of the quantum torus is the family of monomials. -/
theorem basis_apply (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (k : E) :
    QuantumTorus.basis (R := R) ω B k = QuantumTorus.monomial R ω B k := by
  rw [QuantumTorus.basis, Module.Basis.coe_mk]

/-- Distinct exponent vectors give distinct monomials over a nontrivial ring. -/
theorem monomial_injective [Nontrivial R] (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :
    Function.Injective (QuantumTorus.monomial R ω B) := fun a b h =>
  (QuantumTorus.basis (R := R) ω B).injective (by rw [basis_apply, basis_apply, h])

/-- An element that commutes with every monomial is central. -/
theorem mem_center_of_monomial (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (z : QuantumTorus R ω B)
    (h : ∀ b, QuantumTorus.monomial R ω B b * z = z * QuantumTorus.monomial R ω B b) :
    z ∈ Subalgebra.center R (QuantumTorus R ω B) := by
  refine Subalgebra.mem_center_iff.2 fun x => ?_
  have := LinearMap.congr_fun ((QuantumTorus.basis (R := R) ω B).ext
    (f₁ := LinearMap.mulRight R z) (f₂ := LinearMap.mulLeft R z) fun b => by
      rw [basis_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, h]) x
  simpa using this

end Helpers

section General

variable (Δ : CombinatorialTriangulation) (R : Type*) [CommRing R]

/-- The displayed formula of the page: for any numbering `e₁, …, eₙ` of the edges, `H_v` is the
Weyl quantum ordering `ω^{-Σ_{i<j} k_i k_j σ_ij} Z₁^{k₁} ⋯ Zₙ^{kₙ}` of the monomial with exponents
`k_i`, the number of ends of `e_i` at `v`; here `Z_i` is the generator of `e_i` and
`σ_ij = σ(e_i, e_j)` for the form `σ` of the algebra, so that `Z_i Z_j = ω^{2σ_ij} Z_j Z_i`. -/
theorem centralElement_eq_weylOrder (ω : Rˣ) (v : Δ.Vertex) {n : ℕ} (e : Fin n ≃ Δ.Edge) :
    Δ.centralElement R ω v =
      weylOrder ω
        (fun i => QuantumTorus.monomial R ω (-Δ.weilPetersson) (Pi.single (e i) 1) ^
          Δ.endpointCount v (e i))
        (fun i j => (Δ.endpointCount v (e i) : ℤ) * Δ.endpointCount v (e j) *
          (-Δ.weilPetersson) (Pi.single (e i) 1) (Pi.single (e j) 1)) := by
  simp only [weylOrder, Skein.weylOrdering, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  exact centralElement_eq_prod Δ R ω v e

/-- The same formula written out, `H_v = ω^{-Σ_{i<j} k_i k_j σ_ij} · Z₁^{k₁} ⋯ Zₙ^{kₙ}`, with the
product of the powers of the generators taken in the order of the numbering. -/
theorem centralElement_eq_smul_prod (ω : Rˣ) (v : Δ.Vertex) {n : ℕ} (e : Fin n ≃ Δ.Edge) :
    Δ.centralElement R ω v =
      ((ω ^ (-∑ i, ∑ j, if i < j then
          (Δ.endpointCount v (e i) : ℤ) * Δ.endpointCount v (e j) *
            (-Δ.weilPetersson) (Pi.single (e i) 1) (Pi.single (e j) 1) else 0) : Rˣ) : R) •
        (List.ofFn fun i => QuantumTorus.monomial R ω (-Δ.weilPetersson) (Pi.single (e i) 1) ^
          Δ.endpointCount v (e i)).prod :=
  centralElement_eq_prod Δ R ω v e

/-- The generators obey `Z_a Z_b = ω^{2σ(a,b)} Z_b Z_a`, the relation against which the Weyl
ordering of `H_v` is normalised. -/
theorem monomial_mul_comm (ω : Rˣ) (a b : Δ.Edge → ℤ) :
    QuantumTorus.monomial R ω (-Δ.weilPetersson) a * QuantumTorus.monomial R ω (-Δ.weilPetersson) b =
      ((ω ^ (2 * (-Δ.weilPetersson) a b) : Rˣ) : R) •
        (QuantumTorus.monomial R ω (-Δ.weilPetersson) b *
          QuantumTorus.monomial R ω (-Δ.weilPetersson) a) := by
  rw [monomial_mul_monomial, monomial_mul_monomial, smul_smul, ← Units.val_mul, ← zpow_add,
    add_comm b a]
  congr 3
  have h := weilPetersson_swap Δ a b
  simp only [LinearMap.neg_apply] at h ⊢
  omega

/-- The exponents of `H_v` are the numbers `k_i ∈ {0, 1, 2}` of ends at `v`, and they add up to
`2` over the vertices: every edge has two ends. -/
theorem centralElement_exponents [Fintype Δ.Vertex] (ω : Rˣ) :
    ∃ k : Δ.Vertex → Δ.Edge → ℕ, (∀ v e, k v e ≤ 2) ∧ (∀ e, ∑ v, k v e = 2) ∧
      ∀ v, Δ.centralElement R ω v =
        QuantumTorus.monomial R ω (-Δ.weilPetersson) fun e => (k v e : ℤ) :=
  ⟨fun v e => Δ.endpointCount v e, endpointCount_le_two Δ, sum_endpointCount Δ, fun _ => rfl⟩

/-- `H_v` lies in the balanced subalgebra `Z^ω(λ)`, the one generated by the monomials whose
exponents have an even sum around every face. -/
theorem centralElement_mem_balanced (ω : Rˣ) (v : Δ.Vertex) :
    Δ.centralElement R ω v ∈ Algebra.adjoin R
      (QuantumTorus.monomial R ω (-Δ.weilPetersson) '' (Δ.balancedMaps : Set (Δ.Edge → ℤ))) :=
  Algebra.subset_adjoin ⟨_, endpointCount_mem_balancedMaps Δ v, rfl⟩

/-- `H_v` is central: on a triangulation of a closed surface (every edge has two sides) it
commutes with every element of the Chekhov–Fock algebra `T^ω(λ)`, in particular with the balanced
subalgebra. -/
theorem centralElement_mem_center
    (hΔ : ∀ e, Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2) (ω : Rˣ) (v : Δ.Vertex) :
    Δ.centralElement R ω v ∈ Subalgebra.center R (Δ.SquareRootTorus R ω) := by
  refine mem_center_of_monomial R ω _ _ fun b => ?_
  have h₁ := weilPetersson_endpointCount_eq_zero Δ hΔ v b
  have h₂ := weilPetersson_swap Δ (fun e => (Δ.endpointCount v e : ℤ)) b
  rw [CombinatorialTriangulation.centralElement, monomial_mul_monomial, monomial_mul_monomial,
    add_comm b]
  simp only [LinearMap.neg_apply, h₁, h₂, neg_zero]

/-- Distinct vertices have distinct central elements: some edge at `v` leaves a face in which it
does not end twice at another vertex. -/
theorem centralElement_injective [Nontrivial R] (ω : Rˣ) :
    Function.Injective (Δ.centralElement R ω) := by
  classical
  intro v w h
  have hk : ∀ e, Δ.endpointCount v e = Δ.endpointCount w e := fun e => by
    have := congrFun (monomial_injective R ω _ h) e
    exact_mod_cast this
  by_contra hvw
  obtain ⟨⟨f, i⟩, rfl⟩ : ∃ p, Δ.vertex p = v := Quot.exists_rep v
  have e0 := hk (Δ.side f i)
  have e1 := hk (Δ.side f (i + 1))
  have e2 := hk (Δ.side f (i + 2))
  rw [endpointCount_eq Δ rfl, endpointCount_eq Δ rfl] at e0 e1 e2
  have hi : ∀ i : Fin 3, i + 2 + 1 = i := by decide
  have hi' : ∀ i : Fin 3, i + 1 + 1 = i + 2 := by decide
  rw [hi] at e2
  rw [hi'] at e1
  have hvw' : ¬ Δ.vertex (f, i) = w := hvw
  simp only [if_true, hvw', if_false] at e0 e1 e2
  by_cases a1 : Δ.vertex (f, i + 1) = Δ.vertex (f, i) <;>
  by_cases b1 : Δ.vertex (f, i + 1) = w <;>
  by_cases a2 : Δ.vertex (f, i + 2) = Δ.vertex (f, i) <;>
  by_cases b2 : Δ.vertex (f, i + 2) = w <;>
  simp [a1, b1, a2, b2] at e0 e1 e2 <;> simp_all

end General

section Torus

variable (R : Type*) [CommRing R]

/-- The triangulation of the torus with one vertex: two faces whose sides are glued in pairs,
side `i` of the one to side `i` of the other, along three edges. -/
abbrev torus : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- All six corners of the two faces are one vertex. -/
theorem torus_vertex_eq (p q : torus.Face × Fin 3) : torus.vertex p = torus.vertex q := by
  have g : ∀ i : Fin 3, torus.vertex ((0 : Fin 2), i) = torus.vertex ((1 : Fin 2), i + 1) ∧
      torus.vertex ((0 : Fin 2), i + 1) = torus.vertex ((1 : Fin 2), i) := fun i =>
    vertex_glue torus (f := (0 : Fin 2)) (g := (1 : Fin 2)) (i := i) (j := i)
      (fun h => absurd (congrArg Prod.fst h) (show ¬ (0 : Fin 2) = 1 by decide)) rfl
  obtain ⟨a0, b0⟩ := g 0
  obtain ⟨a1, b1⟩ := g 1
  obtain ⟨a2, b2⟩ := g 2
  have key : ∀ r : torus.Face × Fin 3,
      torus.vertex r = torus.vertex ((0 : Fin 2), (0 : Fin 3)) := by
    rintro ⟨f, i⟩
    fin_cases f <;> fin_cases i
    · rfl
    · exact a1.trans b2.symm
    · exact b1.trans a0.symm
    · exact b0.symm.trans (a1.trans b2.symm)
    · exact a0.symm
    · exact b2.symm
  exact (key p).trans (key q).symm

/-- The torus triangulation has a single vertex. -/
theorem torus_vertex_subsingleton (v w : torus.Vertex) : v = w := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep v
  obtain ⟨q, rfl⟩ := Quot.exists_rep w
  exact torus_vertex_eq p q

/-- On the one-vertex triangulation of the torus each of the three edges ends twice at the
vertex, and `H_v = [Z₁² Z₂² Z₃²]`. -/
theorem centralElement_torus (ω : Rˣ) (v : torus.Vertex) :
    torus.centralElement R ω v =
      QuantumTorus.monomial R ω (-torus.weilPetersson) fun _ => 2 := by
  classical
  have hk : ∀ e : torus.Edge, torus.endpointCount v e = 2 := fun e => by
    rw [endpointCount_eq torus (v := v) (e := e) (f := (0 : Fin 2)) (i := e) rfl,
      if_pos (torus_vertex_subsingleton _ _), if_pos (torus_vertex_subsingleton _ _)]
  unfold CombinatorialTriangulation.centralElement
  congr 1
  funext e
  rw [hk e]
  rfl

/-- The torus has no boundary edge, so its `H_v` is central. -/
theorem centralElement_torus_mem_center (ω : Rˣ) (v : torus.Vertex) :
    torus.centralElement R ω v ∈ Subalgebra.center R (torus.SquareRootTorus R ω) :=
  centralElement_mem_center torus R (by
    intro e
    rw [Nat.card_eq_fintype_card]
    revert e
    decide) ω v

end Torus

section Tetrahedron

variable (R : Type*) [CommRing R]

/-- The boundary of a tetrahedron with vertices `0, 1, 2, 3`: the faces `012`, `031`, `132`, `023`,
each with its sides in cyclic order, and the edges `01`, `12`, `02`, `03`, `13`, `23` numbered
`0, …, 5`. -/
abbrev tetra : CombinatorialTriangulation where
  Edge := Fin 6
  Face := Fin 4
  side := ![![0, 1, 2], ![3, 4, 0], ![4, 5, 1], ![2, 5, 3]]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The vertex of the tetrahedron at each corner of each face. -/
def tetraLabel (p : Fin 4 × Fin 3) : Fin 4 :=
  (![![0, 1, 2], ![0, 3, 1], ![1, 3, 2], ![0, 2, 3]] : Fin 4 → Fin 3 → Fin 4) p.1 p.2

/-- Glued corners carry the same vertex of the tetrahedron. -/
theorem tetraLabel_glue : ∀ (f g : Fin 4) (i j : Fin 3), (f, i) ≠ (g, j) →
    (![![0, 1, 2], ![3, 4, 0], ![4, 5, 1], ![2, 5, 3]] : Fin 4 → Fin 3 → Fin 6) f i =
      (![![0, 1, 2], ![3, 4, 0], ![4, 5, 1], ![2, 5, 3]] : Fin 4 → Fin 3 → Fin 6) g j →
    tetraLabel (f, i) = tetraLabel (g, j + 1) := by
  decide

/-- The vertex of the tetrahedron at a vertex of the triangulation. -/
def tetraVertexLabel : tetra.Vertex → Fin 4 :=
  Quot.lift tetraLabel (by
    rintro a b ⟨f, g, i, j, hne, hs, rfl, rfl⟩
    exact tetraLabel_glue f g i j hne hs)

/-- A corner at another vertex of the tetrahedron is not the vertex `0`. -/
theorem tetra_vertex_ne (p : Fin 4 × Fin 3) (hp : tetraLabel p ≠ 0) :
    ¬ tetra.vertex p = tetra.vertex ((0 : Fin 4), (0 : Fin 3)) := fun h =>
  hp (congrArg tetraVertexLabel h)

/-- The corner `0` of the face `031` is the vertex `0`. -/
theorem tetra_vertex_one : tetra.vertex ((1 : Fin 4), (0 : Fin 3)) =
    tetra.vertex ((0 : Fin 4), (0 : Fin 3)) :=
  ((vertex_glue tetra (f := (0 : Fin 4)) (g := (1 : Fin 4)) (i := 0) (j := 2)
    (by decide) rfl).1).symm

/-- The numbers of ends of the six edges at the vertex `0`. -/
theorem tetra_endpointCount :
    (fun e => tetra.endpointCount (tetra.vertex ((0 : Fin 4), (0 : Fin 3))) e) =
      ![1, 0, 1, 1, 0, 0] := by
  have k0 := endpointCount_eq tetra (v := tetra.vertex ((0 : Fin 4), (0 : Fin 3)))
    (e := (0 : Fin 6)) (f := (0 : Fin 4)) (i := (0 : Fin 3)) rfl
  have k1 := endpointCount_eq tetra (v := tetra.vertex ((0 : Fin 4), (0 : Fin 3)))
    (e := (1 : Fin 6)) (f := (0 : Fin 4)) (i := (1 : Fin 3)) rfl
  have k2 := endpointCount_eq tetra (v := tetra.vertex ((0 : Fin 4), (0 : Fin 3)))
    (e := (2 : Fin 6)) (f := (0 : Fin 4)) (i := (2 : Fin 3)) rfl
  have k3 := endpointCount_eq tetra (v := tetra.vertex ((0 : Fin 4), (0 : Fin 3)))
    (e := (3 : Fin 6)) (f := (1 : Fin 4)) (i := (0 : Fin 3)) rfl
  have k4 := endpointCount_eq tetra (v := tetra.vertex ((0 : Fin 4), (0 : Fin 3)))
    (e := (4 : Fin 6)) (f := (1 : Fin 4)) (i := (1 : Fin 3)) rfl
  have k5 := endpointCount_eq tetra (v := tetra.vertex ((0 : Fin 4), (0 : Fin 3)))
    (e := (5 : Fin 6)) (f := (2 : Fin 4)) (i := (1 : Fin 3)) rfl
  rw [if_pos rfl, if_neg (tetra_vertex_ne _ (by decide))] at k0
  rw [if_neg (tetra_vertex_ne _ (by decide)), if_neg (tetra_vertex_ne _ (by decide))] at k1
  rw [if_neg (tetra_vertex_ne _ (by decide)),
    if_pos (show tetra.vertex ((0 : Fin 4), (2 : Fin 3) + 1) = tetra.vertex (0, 0) from rfl)] at k2
  rw [if_pos tetra_vertex_one, if_neg (tetra_vertex_ne _ (by decide))] at k3
  rw [if_neg (tetra_vertex_ne _ (by decide)), if_neg (tetra_vertex_ne _ (by decide))] at k4
  rw [if_neg (tetra_vertex_ne _ (by decide)), if_neg (tetra_vertex_ne _ (by decide))] at k5
  funext e
  fin_cases e
  exacts [k0, k1, k2, k3, k4, k5]

/-- At the vertex `0` of the tetrahedron the three edges `01`, `02`, `03` end once and the other
three not at all, so `H_v = [Z₀₁ Z₀₂ Z₀₃]`. -/
theorem centralElement_tetra (ω : Rˣ) :
    tetra.centralElement R ω (tetra.vertex ((0 : Fin 4), (0 : Fin 3))) =
      QuantumTorus.monomial R ω (-tetra.weilPetersson) ![1, 0, 1, 1, 0, 0] := by
  unfold CombinatorialTriangulation.centralElement
  congr 1
  funext e
  rw [congrFun tetra_endpointCount e]
  fin_cases e <;> rfl

/-- Counterclockwise around the vertex `0` of the tetrahedron the edges come in the cyclic
order `01`, `02`, `03`, so that `σ(01, 02) = σ(02, 03) = 1` and `σ(01, 03) = -1`. -/
theorem tetra_sigma :
    (-tetra.weilPetersson) (Pi.single 0 1) (Pi.single 2 1) = 1 ∧
      (-tetra.weilPetersson) (Pi.single 2 1) (Pi.single 3 1) = 1 ∧
      (-tetra.weilPetersson) (Pi.single 0 1) (Pi.single 3 1) = -1 := by
  simp only [LinearMap.neg_apply]
  decide

/-- Written out in the generators: at the vertex `0` of the tetrahedron
`H_v = ω⁻¹ Z₀₁ Z₀₂ Z₀₃`, the exponent being `-(σ(01, 02) + σ(01, 03) + σ(02, 03)) = -1`. -/
theorem centralElement_tetra_eq_mul (ω : Rˣ) :
    tetra.centralElement R ω (tetra.vertex ((0 : Fin 4), (0 : Fin 3))) =
      ((ω⁻¹ : Rˣ) : R) •
        (QuantumTorus.monomial R ω (-tetra.weilPetersson) (Pi.single 0 1) *
          QuantumTorus.monomial R ω (-tetra.weilPetersson) (Pi.single 2 1) *
          QuantumTorus.monomial R ω (-tetra.weilPetersson) (Pi.single 3 1)) := by
  obtain ⟨h₁, h₂, h₃⟩ := tetra_sigma
  have hk : (![1, 0, 1, 1, 0, 0] : Fin 6 → ℤ) = Pi.single 0 1 + Pi.single 2 1 + Pi.single 3 1 := by
    decide
  rw [centralElement_tetra, monomial_mul_monomial, smul_mul_assoc, monomial_mul_monomial,
    smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, map_add, LinearMap.add_apply, h₁, h₂,
    h₃, hk]
  simp

end Tetrahedron

section Triangle

variable (R : Type*) [CommRing R]

/-- A single triangle with three free sides: a disk, not a closed surface. -/
abbrev triangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 1
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- No two corners of the single triangle are glued. -/
def triangleCorner : triangle.Vertex → Fin 1 × Fin 3 :=
  Quot.lift id (by
    rintro a b ⟨f, g, i, j, hne, hs, rfl, rfl⟩
    exact absurd (Prod.ext (Subsingleton.elim f g) hs) hne)

/-- The numbers of ends of the three sides at the corner `1`. -/
theorem triangle_endpointCount :
    (fun e => triangle.endpointCount (triangle.vertex ((0 : Fin 1), (1 : Fin 3))) e) =
      ![1, 1, 0] := by
  have ne : ∀ p : Fin 1 × Fin 3, p ≠ (0, 1) →
      ¬ triangle.vertex p = triangle.vertex ((0 : Fin 1), (1 : Fin 3)) := fun p hp h =>
    hp (congrArg triangleCorner h)
  have k0 := endpointCount_eq triangle (v := triangle.vertex ((0 : Fin 1), (1 : Fin 3)))
    (e := (0 : Fin 3)) (f := (0 : Fin 1)) (i := (0 : Fin 3)) rfl
  have k1 := endpointCount_eq triangle (v := triangle.vertex ((0 : Fin 1), (1 : Fin 3)))
    (e := (1 : Fin 3)) (f := (0 : Fin 1)) (i := (1 : Fin 3)) rfl
  have k2 := endpointCount_eq triangle (v := triangle.vertex ((0 : Fin 1), (1 : Fin 3)))
    (e := (2 : Fin 3)) (f := (0 : Fin 1)) (i := (2 : Fin 3)) rfl
  rw [if_neg (ne _ (by decide)),
    if_pos (show triangle.vertex ((0 : Fin 1), (0 : Fin 3) + 1) = triangle.vertex (0, 1) from rfl)]
    at k0
  rw [if_pos rfl, if_neg (ne _ (by decide))] at k1
  rw [if_neg (ne _ (by decide)), if_neg (ne _ (by decide))] at k2
  funext e
  fin_cases e
  exacts [k0, k1, k2]

/-- On a single triangle `H_v = [Z_a Z_b]` for the two sides `a`, `b` at the corner `v`. -/
theorem centralElement_triangle (ω : Rˣ) :
    triangle.centralElement R ω (triangle.vertex ((0 : Fin 1), (1 : Fin 3))) =
      QuantumTorus.monomial R ω (-triangle.weilPetersson) ![1, 1, 0] := by
  unfold CombinatorialTriangulation.centralElement
  congr 1
  funext e
  rw [congrFun triangle_endpointCount e]
  fin_cases e <;> rfl

/-- The hypothesis that the surface is closed is needed: on a single triangle, over `ℚ` with
`ω = 2`, the element `H_v` does not commute with the generator of a side at `v`. -/
theorem centralElement_triangle_not_mem_center :
    triangle.centralElement ℚ (Units.mk0 2 two_ne_zero)
        (triangle.vertex ((0 : Fin 1), (1 : Fin 3))) ∉
      Subalgebra.center ℚ (triangle.SquareRootTorus ℚ (Units.mk0 2 two_ne_zero)) := by
  intro h
  have hc := Subalgebra.mem_center_iff.1 h
    (QuantumTorus.monomial ℚ (Units.mk0 2 two_ne_zero) (-triangle.weilPetersson) ![1, 0, 0])
  rw [centralElement_triangle, monomial_mul_monomial, monomial_mul_monomial] at hc
  have e1 : (-triangle.weilPetersson) ![1, 0, 0] ![1, 1, 0] = -1 := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, weilPetersson_apply]
    decide
  have e2 : (-triangle.weilPetersson) ![1, 1, 0] ![1, 0, 0] = 1 := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, weilPetersson_apply]
    decide
  have e3 : (![1, 0, 0] : Fin 3 → ℤ) + ![1, 1, 0] = ![1, 1, 0] + ![1, 0, 0] := add_comm _ _
  rw [e1, e2, e3] at hc
  have hb := (QuantumTorus.basis (R := ℚ) (Units.mk0 2 two_ne_zero)
    (-triangle.weilPetersson)).ne_zero (![1, 1, 0] + ![1, 0, 0])
  rw [basis_apply] at hb
  rw [Algebra.smul_def, Algebra.smul_def] at hc
  have h0 : algebraMap ℚ (triangle.SquareRootTorus ℚ (Units.mk0 2 two_ne_zero))
      ((2 : ℚ)⁻¹ - 2) * QuantumTorus.monomial ℚ (Units.mk0 2 two_ne_zero)
        (-triangle.weilPetersson) (![1, 1, 0] + ![1, 0, 0]) = 0 := by
    rw [map_sub, sub_mul, sub_eq_zero]
    simpa [Units.val_zpow_eq_zpow_val] using hc
  refine hb ?_
  have h1 := congrArg (fun x => algebraMap ℚ (triangle.SquareRootTorus ℚ
    (Units.mk0 2 two_ne_zero)) ((2 : ℚ)⁻¹ - 2)⁻¹ * x) h0
  simp only [mul_zero, ← mul_assoc, ← map_mul] at h1
  rwa [inv_mul_cancel₀ (by norm_num), map_one, one_mul] at h1

end Triangle

end ChekhovFockSanity
