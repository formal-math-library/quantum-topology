import Canon.Soergel.Basic
import Canon.Soergel.Rouquier
import Canon.Soergel.Bimodule.Sanity
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.CochainComplex
import Canon.Lemmas.Soergel.Invariance

/-!
# Tests for complexes of graded bimodules, the regular bimodule and the grading shifts

Consequences of the axioms of a complex of graded bimodules, with examples whose differential is
not zero and whose two actions differ; the cochain complex of Mathlib that a complex of graded
bimodules gives in each internal degree; the two graded actions of the polynomial ring that the
multiplications by the variables generate; the values of the regular bimodule, whose graded rank is
`1 / (1 - q) ^ n` in the variable `q = Q²`; the grading shifts `Q^a T^b`, with the sign of the
differential, the conventions of the two sources and the comparison with the shift of cochain
complexes in Mathlib; and the examples of the sources, the bimodule `B_i`, a tensor product over
the invariant polynomials with an odd shift, and the two-term complexes of a crossing and of its
inverse, with the values that tell them from the polynomial ring and from a contractible complex,
and the Rouquier complexes built from them.
-/

namespace Soergel

open TensorProduct

variable {k : Type} [CommRing k] {n : ℕ}

/-! ### Complexes of graded bimodules -/

/-- The differential squares to zero. -/
theorem d_d_eq_zero (M : BimoduleComplex k n) (m : M.carrier) : M.d (M.d m) = 0 :=
  M.d_d_apply m

/-- The homogeneous parts span the module. -/
theorem iSup_piece_eq_top (M : BimoduleComplex k n) : ⨆ p : ℤ × ℤ, M.piece p.1 p.2 = ⊤ :=
  M.isInternal.submodule_iSup_eq_top

/-- An element that is homogeneous of two different bidegrees is zero. -/
theorem eq_zero_of_mem_piece_of_mem_piece (M : BimoduleComplex k n) {a b a' b' : ℤ}
    (h : (a, b) ≠ (a', b')) {m : M.carrier} (hm : m ∈ M.piece a b) (hm' : m ∈ M.piece a' b') :
    m = 0 := by
  have hdis := M.isInternal.submodule_iSupIndep.pairwiseDisjoint h
  exact (Submodule.disjoint_def.mp hdis) m hm hm'

/-- Every element is in exactly one way a finite sum of elements of the homogeneous parts. -/
theorem existsUnique_finsupp_piece (M : BimoduleComplex k n) (m : M.carrier) :
    ∃! f : ℤ × ℤ →₀ M.carrier, (∀ p, f p ∈ M.piece p.1 p.2) ∧ f.sum (fun _ x => x) = m := by
  classical
  obtain ⟨f, hf, hfm⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun p : ℤ × ℤ => M.piece p.1 p.2) m).1 (iSup_piece_eq_top M ▸ Submodule.mem_top)
  refine ⟨f, ⟨hf, hfm⟩, fun g hg => Finsupp.ext fun p => ?_⟩
  have hsum : ∀ h : ℤ × ℤ →₀ M.carrier, h.support ⊆ insert p (f.support ∪ g.support) →
      h.sum (fun _ x => x) = ∑ i ∈ insert p (f.support ∪ g.support), h i := fun h hh =>
    Finsupp.sum_of_support_subset h hh _ fun _ _ => rfl
  refine (iSupIndep_iff_finsetSum_eq_imp_eq _).1 M.isInternal.submodule_iSupIndep
    (insert p (f.support ∪ g.support)) g f (fun i _ => ⟨hg.1 i, hf i⟩) ?_ p
    (Finset.mem_insert_self p _)
  rw [← hsum g (Finset.subset_union_right.trans (Finset.subset_insert _ _)),
    ← hsum f (Finset.subset_union_left.trans (Finset.subset_insert _ _)), hg.2, hfm]

/-- The left multiplication by a variable raises the internal degree by two, the right
multiplication as well, and the differential raises the homological degree by one. -/
theorem xl_xr_d_mem (M : BimoduleComplex k n) (i : Fin n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) :
    M.xl i m ∈ M.piece (a + 2) b ∧ M.xr i m ∈ M.piece (a + 2) b ∧ M.d m ∈ M.piece a (b + 1) :=
  ⟨M.xl_mem i a b m hm, M.xr_mem i a b m hm, M.d_mem a b m hm⟩

/-- The differential vanishes on a homogeneous part when the part one homological degree higher
is zero. -/
theorem d_eq_zero_of_piece_succ_eq_bot (M : BimoduleComplex k n) {a b : ℤ}
    (h : M.piece a (b + 1) = ⊥) {m : M.carrier} (hm : m ∈ M.piece a b) : M.d m = 0 := by
  have h1 := M.d_mem a b m hm
  rwa [h, Submodule.mem_bot] at h1

/-- In each internal degree a complex of graded bimodules is a cochain complex in the sense of
Mathlib: there is a cochain complex of modules over the ground ring whose term of degree `b` is
the part `M.piece a b` and whose differential from degree `b` to degree `b + 1` is the
differential of `M`. -/
theorem exists_cochainComplex_piece (M : BimoduleComplex k n) (a : ℤ) :
    ∃ (C : CochainComplex (ModuleCat.{0} k) ℤ) (e : ∀ b : ℤ, C.X b ≃ₗ[k] M.piece a b),
      ∀ (b : ℤ) (x : C.X b),
        ((e (b + 1) ((C.d b (b + 1)).hom x) : M.piece a (b + 1)) : M.carrier) = M.d (e b x) := by
  refine ⟨M.strand a, fun b => LinearEquiv.refl k _, fun b x => ?_⟩
  rw [BimoduleComplex.strand_d M a b (b + 1) rfl]
  rfl

/-- The left and the right multiplications commute with each other and with the differential. -/
theorem xl_xr_d_comm (M : BimoduleComplex k n) (i j : Fin n) (m : M.carrier) :
    M.xl i (M.xr j m) = M.xr j (M.xl i m) ∧ M.d (M.xl i m) = M.xl i (M.d m) ∧
      M.d (M.xr i m) = M.xr i (M.d m) :=
  ⟨M.xl_xr_comm_apply i j m, M.d_xl_apply i m, M.d_xr_apply i m⟩

/-- A linear map that preserves a decomposition into homogeneous parts and shifts the bidegree
by a nonzero amount is not the identity unless the module is zero. -/
theorem subsingleton_of_shifting_eq_id (M : BimoduleComplex k n) (f : M.carrier →ₗ[k] M.carrier)
    (u v : ℤ) (huv : (u, v) ≠ (0, 0)) (hf : ∀ a b m, m ∈ M.piece a b → f m ∈ M.piece (a + u) (b + v))
    (hid : f = LinearMap.id) : Subsingleton M.carrier := by
  have hz : ∀ a b m, m ∈ M.piece a b → m = 0 := by
    intro a b m hm
    have h1 := hf a b m hm
    rw [hid, LinearMap.id_apply] at h1
    refine eq_zero_of_mem_piece_of_mem_piece M ?_ hm h1
    intro h
    apply huv
    have h2 := congrArg Prod.fst h
    have h3 := congrArg Prod.snd h
    simp only at h2 h3
    ext
    · simp only
      omega
    · simp only
      omega
  have htop : (⊤ : Submodule k M.carrier) ≤ ⊥ := by
    rw [← iSup_piece_eq_top M]
    refine iSup_le fun p m hm => ?_
    rw [Submodule.mem_bot]
    exact hz p.1 p.2 m hm
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := (Submodule.mem_bot k).mp (htop Submodule.mem_top)
  have hy : y = 0 := (Submodule.mem_bot k).mp (htop Submodule.mem_top)
  rw [hx, hy]

/-- The left multiplication by a variable is not the identity of a nonzero complex. -/
theorem subsingleton_of_xl_eq_id (M : BimoduleComplex k n) (i : Fin n)
    (h : M.xl i = LinearMap.id) : Subsingleton M.carrier :=
  subsingleton_of_shifting_eq_id M (M.xl i) 2 0 (by decide)
    (fun a b m hm => by simpa using M.xl_mem i a b m hm) h

/-- The differential is not the identity of a nonzero complex. -/
theorem subsingleton_of_d_eq_id (M : BimoduleComplex k n) (h : M.d = LinearMap.id) :
    Subsingleton M.carrier :=
  subsingleton_of_shifting_eq_id M M.d 0 1 (by decide)
    (fun a b m hm => by simpa using M.d_mem a b m hm) h

/-- The differential of the complex `R → R` given by the identity of the polynomial ring is not
zero: it sends `(1, 0)` to `(0, 1)`. -/
theorem identityCone_d_one (k : Type) [CommRing k] (n : ℕ) :
    (identityCone k n).d ((1, 0) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) = (0, 1) :=
  identityCone_d_apply k n 1 0

/-- On the polynomial ring in two variables twisted by the transposition, the left and the right
multiplication by the first variable differ: they send `1` to the first and to the second
variable. -/
theorem twistedRegular_xl_ne_xr :
    (twistedRegular ℚ 2 (Equiv.swap 0 1)).xl 0 ≠ (twistedRegular ℚ 2 (Equiv.swap 0 1)).xr 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (1 : MvPolynomial (Fin 2) ℚ)
  have h2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * 1 =
      MvPolynomial.X (Equiv.swap (0 : Fin 2) 1 0) * 1 := h1
  rw [mul_one, mul_one, Equiv.swap_apply_left] at h2
  exact absurd (MvPolynomial.X_injective h2) (by decide)

/-! ### The actions of the polynomial ring -/

/-- The left multiplications by the variables extend in exactly one way to an action of the
polynomial ring: there is a unique homomorphism of algebras from the polynomial ring to the
endomorphisms of the complex sending each variable to the left multiplication by it. -/
theorem existsUnique_algHom_xl (M : BimoduleComplex k n) :
    ∃! φ : MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier,
      ∀ i, φ (MvPolynomial.X i) = M.xl i := by
  obtain ⟨φ, hφ⟩ := exists_algHom_X_eq M.xl M.xl_comm
  exact ⟨φ, hφ, fun _ h => MvPolynomial.algHom_ext fun i => (h i).trans (hφ i).symm⟩

/-- The right multiplications by the variables extend in exactly one way to an action of the
polynomial ring. -/
theorem existsUnique_algHom_xr (M : BimoduleComplex k n) :
    ∃! ψ : MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier,
      ∀ i, ψ (MvPolynomial.X i) = M.xr i := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_X_eq M.xr M.xr_comm
  exact ⟨ψ, hψ, fun _ h => MvPolynomial.algHom_ext fun i => (h i).trans (hψ i).symm⟩

/-- The two actions of the polynomial ring make the complex a complex of bimodules: the left
action of a polynomial commutes with the right action of another one, and the differential
commutes with both actions. -/
theorem algHom_xl_xr_d_comm (M : BimoduleComplex k n)
    (φ ψ : MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier)
    (hφ : ∀ i, φ (MvPolynomial.X i) = M.xl i) (hψ : ∀ i, ψ (MvPolynomial.X i) = M.xr i)
    (f g : MvPolynomial (Fin n) k) (m : M.carrier) :
    φ f (ψ g m) = ψ g (φ f m) ∧ M.d (φ f m) = φ f (M.d m) ∧ M.d (ψ g m) = ψ g (M.d m) := by
  have h1 : ∀ i, Commute (φ f) (ψ (MvPolynomial.X i)) := fun i =>
    (commute_algHom_of_commute_X φ (ψ (MvPolynomial.X i)) (fun j => by
      rw [hφ, hψ]
      exact (M.xl_xr_comm j i).symm) f).symm
  have h2 := commute_algHom_of_commute_X ψ (φ f) h1 g
  have h3 := commute_algHom_of_commute_X φ M.d (fun i => by rw [hφ]; exact M.d_xl i) f
  have h4 := commute_algHom_of_commute_X ψ M.d (fun i => by rw [hψ]; exact M.d_xr i) g
  exact ⟨LinearMap.congr_fun h2.eq m, LinearMap.congr_fun h3.eq m, LinearMap.congr_fun h4.eq m⟩

/-- The two actions make a complex of graded bimodules a module over `R ⊗ R`: exactly one
homomorphism of algebras from the tensor product of two copies of the polynomial ring to the
endomorphisms of the complex sends each `x_i ⊗ 1` to the left multiplication by `x_i` and each
`1 ⊗ x_i` to the right multiplication by `x_i`. -/
theorem existsUnique_algHom_tensor (M : BimoduleComplex k n) :
    ∃! Φ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier,
      ∀ i, Φ (MvPolynomial.X i ⊗ₜ[k] 1) = M.xl i ∧ Φ (1 ⊗ₜ[k] MvPolynomial.X i) = M.xr i := by
  obtain ⟨φ, hφ⟩ := exists_algHom_X_eq M.xl M.xl_comm
  obtain ⟨ψ, hψ⟩ := exists_algHom_X_eq M.xr M.xr_comm
  have hc : ∀ f g, Commute (φ f) (ψ g) := by
    intro f g
    have h1 : ∀ i, Commute (φ f) (ψ (MvPolynomial.X i)) := fun i =>
      (commute_algHom_of_commute_X φ (ψ (MvPolynomial.X i)) (fun j => by
        rw [hφ, hψ]
        exact (M.xl_xr_comm j i).symm) f).symm
    exact commute_algHom_of_commute_X ψ (φ f) h1 g
  refine ⟨Algebra.TensorProduct.lift φ ψ hc, fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, hφ]
  · rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, hψ]
  · intro Φ' h'
    refine Algebra.TensorProduct.ext ?_ ?_
    · refine MvPolynomial.algHom_ext fun i => ?_
      change Φ' (MvPolynomial.X i ⊗ₜ[k] 1) =
        Algebra.TensorProduct.lift φ ψ hc (MvPolynomial.X i ⊗ₜ[k] 1)
      rw [(h' i).1, Algebra.TensorProduct.lift_tmul, map_one, mul_one, hφ]
    · refine MvPolynomial.algHom_ext fun i => ?_
      change Φ' (1 ⊗ₜ[k] MvPolynomial.X i) =
        Algebra.TensorProduct.lift φ ψ hc (1 ⊗ₜ[k] MvPolynomial.X i)
      rw [(h' i).2, Algebra.TensorProduct.lift_tmul, map_one, one_mul, hψ]

/-- The two actions are graded: a polynomial of internal degree `a'`, acting on the left or on
the right, raises the internal degree by `a'` and preserves the homological degree. -/
theorem algHom_xl_xr_mem_piece (M : BimoduleComplex k n)
    (φ ψ : MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier)
    (hφ : ∀ i, φ (MvPolynomial.X i) = M.xl i) (hψ : ∀ i, ψ (MvPolynomial.X i) = M.xr i)
    {a' a b : ℤ} {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n a') {m : M.carrier}
    (hm : m ∈ M.piece a b) : φ f m ∈ M.piece (a + a') b ∧ ψ f m ∈ M.piece (a + a') b :=
  ⟨M.algHom_mem_piece φ (fun i a b m hm => by rw [hφ]; exact M.xl_mem i a b m hm) hf hm,
    M.algHom_mem_piece ψ (fun i a b m hm => by rw [hψ]; exact M.xr_mem i a b m hm) hf hm⟩

/-- On the regular bimodule the left and the right action of a polynomial are the
multiplication by it. -/
theorem regular_algHom_apply (k : Type) [CommRing k] (n : ℕ)
    (φ ψ : MvPolynomial (Fin n) k →ₐ[k] Module.End k (MvPolynomial (Fin n) k))
    (hφ : ∀ i, φ (MvPolynomial.X i) = (regular k n).xl i)
    (hψ : ∀ i, ψ (MvPolynomial.X i) = (regular k n).xr i) (f g : MvPolynomial (Fin n) k) :
    φ f g = f * g ∧ ψ f g = f * g := by
  have h1 : φ = Algebra.lmul k (MvPolynomial (Fin n) k) :=
    MvPolynomial.algHom_ext fun i => (hφ i).trans rfl
  have h2 : ψ = Algebra.lmul k (MvPolynomial (Fin n) k) :=
    MvPolynomial.algHom_ext fun i => (hψ i).trans rfl
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-! ### The regular bimodule -/

/-- On the regular bimodule both actions of a variable are the multiplication by it. -/
theorem regular_xl_xr_apply (k : Type) [CommRing k] (n : ℕ) (i : Fin n)
    (f : MvPolynomial (Fin n) k) :
    (regular k n).xl i f = MvPolynomial.X i * f ∧ (regular k n).xr i f = MvPolynomial.X i * f :=
  ⟨rfl, rfl⟩

/-- The regular bimodule is symmetric: the left and the right action of each variable agree. -/
theorem regular_xl_eq_xr (k : Type) [CommRing k] (n : ℕ) (i : Fin n) :
    (regular k n).xl i = (regular k n).xr i :=
  rfl

/-- The regular bimodule has zero differential. -/
theorem regular_d (k : Type) [CommRing k] (n : ℕ) : (regular k n).d = 0 :=
  rfl

/-- The unit of the polynomial ring has bidegree `(0, 0)` and each variable has bidegree
`(2, 0)`. -/
theorem one_X_mem_regular_piece (k : Type) [CommRing k] (n : ℕ) (i : Fin n) :
    (1 : MvPolynomial (Fin n) k) ∈ (regular k n).piece 0 0 ∧
      (MvPolynomial.X i : MvPolynomial (Fin n) k) ∈ (regular k n).piece 2 0 := by
  rw [regular_piece_zero, regular_piece_zero]
  exact ⟨one_mem_polyPiece k n, X_mem_polyPiece k n i⟩

/-- The polynomial ring is a graded ring: the product of polynomials of internal degrees `a` and
`b` has internal degree `a + b`. -/
theorem mul_mem_regular_piece (k : Type) [CommRing k] (n : ℕ) (a b : ℤ)
    (f g : MvPolynomial (Fin n) k) (hf : f ∈ (regular k n).piece a 0)
    (hg : g ∈ (regular k n).piece b 0) : f * g ∈ (regular k n).piece (a + b) 0 := by
  rw [regular_piece_zero] at hf hg ⊢
  exact mul_mem_polyPiece k n a b f g hf hg

/-- A variable does not have internal degree zero or one. -/
theorem X_not_mem_regular_piece (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) ∉ (regular k n).piece 0 0 ∧
      (MvPolynomial.X i : MvPolynomial (Fin n) k) ∉ (regular k n).piece 1 0 := by
  rw [regular_piece_zero, regular_piece_zero]
  have hX : (MvPolynomial.X i : MvPolynomial (Fin n) k) ≠ 0 := MvPolynomial.X_ne_zero i
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := eq_of_mem_polyPiece k n hX h (X_mem_polyPiece k n i)
    norm_num at this
  · have := eq_of_mem_polyPiece k n hX h (X_mem_polyPiece k n i)
    norm_num at this

/-- A monomial of ordinary degree `d` has internal degree `2 d`. -/
theorem monomial_mem_regular_piece (k : Type) [CommRing k] (n : ℕ) (d : Fin n →₀ ℕ) (c : k) :
    MvPolynomial.monomial d c ∈ (regular k n).piece (2 * (d.degree : ℤ)) 0 := by
  rw [regular_piece_zero]
  exact monomial_mem_polyPiece k n d c

/-- The regular bimodule is zero outside homological degree zero, in odd internal degrees and
in negative internal degrees. -/
theorem regular_piece_eq_bot (k : Type) [CommRing k] (n : ℕ) (a b : ℤ)
    (h : b ≠ 0 ∨ Odd a ∨ a < 0) : (regular k n).piece a b = ⊥ := by
  by_cases hb : b = 0
  · subst hb
    rw [regular_piece_zero]
    rcases h with h | h | h
    · exact absurd rfl h
    · exact polyPiece_eq_bot_of_odd k n h
    · exact polyPiece_eq_bot_of_neg k n h
  · exact regular_piece_of_ne k n a hb

/-- The graded rank of the polynomial ring in `n` variables is `1 / (1 - q) ^ n` with `q = Q²`:
the part of internal degree `2 d` is free of rank the number of monomials of degree `d`. -/
theorem finrank_regular_piece (k : Type) [CommRing k] [Nontrivial k] (n d : ℕ) :
    Module.finrank k ((regular k n).piece (2 * (d : ℤ)) 0) = Nat.multichoose n d := by
  rw [regular_piece_zero]
  exact finrank_polyPiece k n d

/-- In two variables the part of internal degree four has rank three. -/
theorem finrank_regular_two_piece_four : Module.finrank ℚ ((regular ℚ 2).piece 4 0) = 3 := by
  have h := finrank_regular_piece ℚ 2 2
  rw [show (2 : ℤ) * ((2 : ℕ) : ℤ) = 4 by norm_num] at h
  rw [h]
  simp

/-! ### Grading shifts -/

/-- The part of bidegree `(a', b')` of `Q^a T^b M` is the part of bidegree `(a' - a, b' - b)`
of `M`. -/
theorem shift_piece (M : BimoduleComplex k n) (a b a' b' : ℤ) :
    (M.shift a b).piece a' b' = M.piece (a' - a) (b' - b) :=
  rfl

/-- The shift functors of Hogancamp and Mellit: `Q(X)^{i,j} = X^{i-1,j}` and
`T(X)^{i,j} = X^{i,j-1}`. -/
theorem shift_Q_T_piece (M : BimoduleComplex k n) (i j : ℤ) :
    (M.shift 1 0).piece i j = M.piece (i - 1) j ∧ (M.shift 0 1).piece i j = M.piece i (j - 1) := by
  rw [shift_piece, shift_piece, sub_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- The shift `(1)` of Elias and Hogancamp, `M(1)^d = M^{1+d}`, is `Q^{-1}`. -/
theorem shift_neg_one_piece (M : BimoduleComplex k n) (d b : ℤ) :
    (M.shift (-1) 0).piece d b = M.piece (1 + d) b := by
  rw [shift_piece, sub_zero, sub_neg_eq_add, add_comm]

/-- The shift does not change the two actions. -/
theorem shift_xl_xr (M : BimoduleComplex k n) (a b : ℤ) (i : Fin n) :
    (M.shift a b).xl i = M.xl i ∧ (M.shift a b).xr i = M.xr i :=
  ⟨rfl, rfl⟩

/-- The differential of `Q^a T^b M` is `(-1)^b` times the differential of `M`: unchanged for even
`b` and negated for odd `b`. -/
theorem shift_d (M : BimoduleComplex k n) (a b : ℤ) :
    (Even b → (M.shift a b).d = M.d) ∧ (Odd b → (M.shift a b).d = -M.d) := by
  have h : (M.shift a b).d = ((b.negOnePow : ℤ) : k) • M.d := rfl
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rw [h, Int.negOnePow_even b hb, Units.val_one, Int.cast_one, one_smul]
  · rw [h, Int.negOnePow_odd b hb, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul]

/-- The shift `T` negates the differential. -/
theorem shift_T_d (M : BimoduleComplex k n) : (M.shift 0 1).d = -M.d :=
  (shift_d M 0 1).2 odd_one

/-- The trivial shift changes neither the parts nor the differential. -/
theorem shift_zero (M : BimoduleComplex k n) (a b : ℤ) :
    (M.shift 0 0).piece a b = M.piece a b ∧ (M.shift 0 0).d = M.d := by
  refine ⟨?_, (shift_d M 0 0).1 (by decide)⟩
  rw [shift_piece, sub_zero, sub_zero]

/-- Shifts compose by adding the exponents. -/
theorem shift_shift (M : BimoduleComplex k n) (a b a' b' c e : ℤ) :
    ((M.shift a b).shift a' b').piece c e = (M.shift (a + a') (b + b')).piece c e ∧
      ((M.shift a b).shift a' b').d = (M.shift (a + a') (b + b')).d := by
  constructor
  · rw [shift_piece, shift_piece, shift_piece, sub_sub, sub_sub, add_comm a' a, add_comm b' b]
  · have h1 : ((M.shift a b).shift a' b').d =
        ((b'.negOnePow : ℤ) : k) • (((b.negOnePow : ℤ) : k) • M.d) := rfl
    have h2 : (M.shift (a + a') (b + b')).d = (((b + b').negOnePow : ℤ) : k) • M.d := rfl
    rw [h1, h2, smul_smul, Int.negOnePow_add, Units.val_mul, Int.cast_mul, mul_comm]

/-- In a fixed internal degree the grading shift `Q^s T^t` is the shift of cochain complexes of
Mathlib. Here `M.strand a` is the cochain complex of modules over the ground ring with the part
`M.piece a b` in degree `b` and the differential of `M`; for the shifted complex it is the shift
by `-t` of `M.strand (a - s)`. -/
theorem shift_strand_iso (M : BimoduleComplex k n) (s t a : ℤ) :
    Nonempty ((M.shift s t).strand a ≅
      (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat k) ℤ) (-t)).obj
        (M.strand (a - s))) :=
  ⟨M.strandShiftIso s t a⟩

/-- The unit of the polynomial ring has bidegree `(a, b)` in `Q^a T^b R`. -/
theorem one_mem_shift_regular_piece (k : Type) [CommRing k] (n : ℕ) (a b : ℤ) :
    (1 : MvPolynomial (Fin n) k) ∈ ((regular k n).shift a b).piece a b := by
  rw [shift_piece, sub_self, sub_self, regular_piece_zero]
  exact one_mem_polyPiece k n

/-- The unit of the polynomial ring does not have bidegree `(0, 0)` in `Q R`. -/
theorem one_not_mem_shift_regular_piece (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) :
    (1 : MvPolynomial (Fin n) k) ∉ ((regular k n).shift 1 0).piece 0 0 := by
  rw [shift_piece, sub_self, regular_piece_zero, polyPiece_eq_bot_of_neg k n (by norm_num)]
  exact one_ne_zero

/-! ### The bimodule `B_i` and the complexes of a crossing -/

section Crossing

open TensorProduct

/-- The bimodule `B_i = R ⊗_{R^{s_i}} R(1)` is a complex of graded bimodules with zero
differential that lies in homological degree zero, and its generator `1 ⊗ 1` has the odd
internal degree `-1`. -/
theorem soergel_d_piece (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    (soergel k n i).d = 0 ∧ (∀ a b : ℤ, b ≠ 0 → (soergel k n i).piece a b = ⊥) ∧
      (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) ∈
        (soergel k n i).piece (-1) 0 := by
  refine ⟨rfl, fun a b hb => ?_, ?_⟩
  · change (if b = 0 then soergelPiece k n i (a + 1) else ⊥) = _
    exact if_neg hb
  · change _ ∈ (if (0 : ℤ) = 0 then soergelPiece k n i (-1 + 1) else ⊥)
    rw [if_pos rfl]
    refine Submodule.subset_span ⟨0, 1, 1, one_mem_polyPiece k n, ?_, rfl⟩
    rw [show (-1 : ℤ) + 1 - 0 = 0 by norm_num]
    exact one_mem_polyPiece k n

/-- The tensor product in `B_i` is taken over the polynomials invariant under the transposition
of the two strands of the crossing. The left action of a variable multiplies the left factor of
the generator `1 ⊗ 1` and its right action multiplies the right factor, and the sum of the two
variables of the crossing acts on the generator in the same way from the left and from the
right. -/
theorem soergel_xl_xr_one_tmul_one (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    (soergel k n i).xl j
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) =
        (MvPolynomial.X j : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
          (1 : MvPolynomial (Fin n) k) ∧
      (soergel k n i).xr j
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) =
        (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
          (MvPolynomial.X j : MvPolynomial (Fin n) k) ∧
      (soergel k n i).xl (lo n i)
          ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) +
        (soergel k n i).xl (hi n i)
          ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) =
      (soergel k n i).xr (lo n i)
          ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) +
        (soergel k n i).xr (hi n i)
          ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) := by
  have hl : ∀ j : Fin n, (soergel k n i).xl j
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) =
      (MvPolynomial.X j : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (1 : MvPolynomial (Fin n) k) := fun j => by
    change ((MvPolynomial.X j : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
      (1 : MvPolynomial (Fin n) k)) * ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
      (1 : MvPolynomial (Fin n) k)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
  have hr : ∀ j : Fin n, (soergel k n i).xr j
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) =
      (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (MvPolynomial.X j : MvPolynomial (Fin n) k) := fun j => by
    change ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
      (MvPolynomial.X j : MvPolynomial (Fin n) k)) * ((1 : MvPolynomial (Fin n) k)
      ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
  refine ⟨hl j, hr j, ?_⟩
  rw [hl, hl, hr, hr]
  change (MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (1 : MvPolynomial (Fin n) k) +
      (MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (1 : MvPolynomial (Fin n) k) =
    (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) +
      (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k)
  rw [← add_tmul, ← tmul_add]
  exact tmul_one_eq_one_tmul k n i _ (X_add_X_mem_invariants k n i)

/-- The complex `(B_i → R(1))` of the crossing `σ_i`, built from `B_i` and the polynomial ring:
`B_i` lies in homological degree `0` and `R(1)` in homological degree `1`, there is nothing in
the other homological degrees, and the differential sends the generator `1 ⊗ 1` of `B_i`, of
bidegree `(-1, 0)`, to the unit of `R(1)`, of bidegree `(-1, 1)`. -/
theorem positiveEH_piece_d (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    (∀ a b : ℤ, b ≠ 0 → b ≠ 1 → (positiveEH k n i).piece a b = ⊥) ∧
      (((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k),
          (0 : MvPolynomial (Fin n) k)) : (positiveEH k n i).carrier) ∈
        (positiveEH k n i).piece (-1) 0 ∧
      (((0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
          (1 : MvPolynomial (Fin n) k)) : (positiveEH k n i).carrier) ∈
        (positiveEH k n i).piece (-1) 1 ∧
      (positiveEH k n i).d (((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
          (1 : MvPolynomial (Fin n) k), (0 : MvPolynomial (Fin n) k)) :
            (positiveEH k n i).carrier) =
        (((0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
          (1 : MvPolynomial (Fin n) k)) : (positiveEH k n i).carrier) := by
  refine ⟨fun a b h0 h1 => ?_, ?_, ?_, ?_⟩
  · change ((soergel k n i).piece a b).prod ((regular k n).piece (a - -1) (b - 1)) = ⊥
    rw [(soergel_d_piece k n i).2.1 a b h0, regular_piece_of_ne k n _ (by omega : b - 1 ≠ 0)]
    exact Submodule.prod_bot
  · exact Submodule.mem_prod.mpr ⟨(soergel_d_piece k n i).2.2, zero_mem _⟩
  · refine Submodule.mem_prod.mpr ⟨zero_mem _, ?_⟩
    change (1 : MvPolynomial (Fin n) k) ∈ (regular k n).piece (-1 - -1) (1 - 1)
    rw [show (-1 : ℤ) - -1 = 0 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num, regular_piece_zero]
    exact one_mem_polyPiece k n
  · change ((0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
      mulMap k n i ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (1 : MvPolynomial (Fin n) k)) +
        (((1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k)) = _
    rw [smul_zero, add_zero, mulMap_tmul, mul_one]
    rfl

/-- The complex `(R(-1) → B_i)` of the inverse crossing: `R(-1)` lies in homological degree `-1`
and `B_i` in homological degree `0`, and the differential sends the unit of `R(-1)`, of bidegree
`(1, -1)`, to the element `x_i ⊗ 1 - 1 ⊗ x_{i+1}` of `B_i`, of bidegree `(1, 0)`. -/
theorem negativeEH_piece_d (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    (∀ a b : ℤ, b ≠ -1 → b ≠ 0 → (negativeEH k n i).piece a b = ⊥) ∧
      (((1 : MvPolynomial (Fin n) k),
          (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) :
            (negativeEH k n i).carrier) ∈ (negativeEH k n i).piece 1 (-1) ∧
      (negativeEH k n i).d (((1 : MvPolynomial (Fin n) k),
          (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) :
            (negativeEH k n i).carrier) =
        (((0 : MvPolynomial (Fin n) k),
          (MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
              (1 : MvPolynomial (Fin n) k) -
            (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
              (MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k)) :
            (negativeEH k n i).carrier) := by
  refine ⟨fun a b h0 h1 => ?_, ?_, ?_⟩
  · change ((regular k n).piece (a - 1) (b - -1)).prod ((soergel k n i).piece a b) = ⊥
    rw [(soergel_d_piece k n i).2.1 a b h1, regular_piece_of_ne k n _ (by omega : b - -1 ≠ 0)]
    exact Submodule.prod_bot
  · refine Submodule.mem_prod.mpr ⟨?_, zero_mem _⟩
    change (1 : MvPolynomial (Fin n) k) ∈ (regular k n).piece (1 - 1) (-1 - -1)
    rw [show (1 : ℤ) - 1 = 0 by norm_num, show (-1 : ℤ) - -1 = 0 by norm_num, regular_piece_zero]
    exact one_mem_polyPiece k n
  · have h : unitMap k n i 1 =
        (MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
            (1 : MvPolynomial (Fin n) k) -
          (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
            (MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) := by
      rw [unitMap_apply, ← Algebra.TensorProduct.one_def, one_mul]
      rfl
    change ((((-1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k),
      unitMap k n i 1 +
        (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) = _
    rw [smul_zero, add_zero, h]
    rfl

end Crossing

/-! ### Values of `B_i`, of the complexes of a crossing and of the Rouquier complexes

What tells `B_i` from the polynomial ring and the complex of a crossing from a contractible
complex: the two actions on `B_i` agree exactly on the invariant polynomials, `B_i` is free of
rank two on each side and lives in odd internal degrees, and the complex of a crossing has a
cocycle that is not a coboundary. The Rouquier complex of a braid word is the tensor product of
such complexes, and a crossing followed by its inverse gives a complex homotopy equivalent to
`R`. -/

section Examples

open TensorProduct

/-- On `B_i` a variable acts on the left through the left factor and on the right through the
right factor, and the differential is zero. -/
theorem soergel_xl_xr_tmul (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (j : Fin n)
    (f g : MvPolynomial (Fin n) k) :
    (soergel k n i).xl j (f ⊗ₜ[invariants k n i] g) =
        (MvPolynomial.X j * f) ⊗ₜ[invariants k n i] g ∧
      (soergel k n i).xr j (f ⊗ₜ[invariants k n i] g) =
        f ⊗ₜ[invariants k n i] (MvPolynomial.X j * g) ∧
      (soergel k n i).d = 0 :=
  ⟨BimoduleTests.soergel_xl_tmul k n i j f g, BimoduleTests.soergel_xr_tmul k n i j f g, rfl⟩

/-- The tensor product defining `B_i` is taken over the invariant polynomials: a polynomial that
is unchanged by the exchange of the variables `x_i` and `x_(i+1)` acts on `B_i` in the same way
from the left and from the right. -/
theorem soergel_algHom_eq_of_rename_swap (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (φ ψ : MvPolynomial (Fin n) k →ₐ[k] Module.End k (soergel k n i).carrier)
    (hφ : ∀ j, φ (MvPolynomial.X j) = (soergel k n i).xl j)
    (hψ : ∀ j, ψ (MvPolynomial.X j) = (soergel k n i).xr j) (j j' : Fin n) (hj : j.1 = i.1)
    (hj' : j'.1 = i.1 + 1) (s : MvPolynomial (Fin n) k)
    (hs : MvPolynomial.rename (Equiv.swap j j') s = s) : φ s = ψ s := by
  have hlo : j = lo n i := Fin.ext hj
  have hhi : j' = hi n i := Fin.ext hj'
  subst hlo hhi
  have hinv : s ∈ invariants k n i := (mem_invariants k n i s).mpr hs
  have key1 : ∀ (p : MvPolynomial (Fin n) k)
      (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
      φ p t = (p ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * t := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro t
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      change a • t = (MvPolynomial.C a ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * t
      rw [← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul, ← TensorProduct.smul_tmul',
        smul_mul_assoc]
      exact congrArg _ (one_mul t).symm
    | add p q hp hq =>
      intro t
      rw [map_add, add_tmul, add_mul, ← hp, ← hq]
      rfl
    | mul_X p l hp =>
      intro t
      rw [map_mul, hφ]
      refine (hp
        ((MvPolynomial.X l ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * t)).trans ?_
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have key2 : ∀ (p : MvPolynomial (Fin n) k)
      (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
      ψ p t = ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] p) * t := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro t
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      change a • t = ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] MvPolynomial.C a) * t
      rw [← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul, TensorProduct.tmul_smul,
        smul_mul_assoc]
      exact congrArg _ (one_mul t).symm
    | add p q hp hq =>
      intro t
      rw [map_add, tmul_add, add_mul, ← hp, ← hq]
      rfl
    | mul_X p l hp =>
      intro t
      rw [map_mul, hψ]
      refine (hp
        (((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] MvPolynomial.X l) * t)).trans ?_
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  refine LinearMap.ext
    fun (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) => ?_
  rw [key1, key2, tmul_one_eq_one_tmul k n i s hinv]

/-- On two strands over the rational numbers the left and the right action of the first variable
on `B_1` are different: `B_1` is not a symmetric bimodule. -/
theorem soergel_xl_ne_xr : (soergel ℚ 2 0).xl 0 ≠ (soergel ℚ 2 0).xr 0 := fun h =>
  BimoduleTests.soergel_xl_ne_xr_rat (LinearMap.congr_fun h _)

/-- The shift in the definition of `B_i` places `1 ⊗ 1` in internal degree `-1`: the part of
bidegree `(-1, 0)` of `B_i` is spanned by `1 ⊗ 1`, which is not zero. -/
theorem soergel_piece_neg_one (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) (i : Fin (n - 1)) :
    (soergel k n i).piece (-1) 0 = Submodule.span k
        {(1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)} ∧
      (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) ≠ 0 :=
  ⟨BimoduleTests.soergel_piece_neg_one k n i, BimoduleTests.one_tmul_one_ne_zero k n i⟩

/-- `B_i` is zero outside homological degree zero, in even internal degrees and in internal
degrees below `-1`. -/
theorem soergel_piece_eq_bot (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (a b : ℤ)
    (h : b ≠ 0 ∨ Even a ∨ a < -1) : (soergel k n i).piece a b = ⊥ := by
  by_cases hb : b = 0
  · subst hb
    rcases h with h | h | h
    · exact absurd rfl h
    · exact BimoduleTests.soergel_piece_eq_bot_of_even k n i h
    · exact BimoduleTests.soergel_piece_eq_bot_of_lt k n i h
  · exact BimoduleTests.soergel_piece_of_ne k n i a hb

/-- `B_i` is free of rank two as a left module over the polynomial ring, on `1 ⊗ 1` and
`1 ⊗ x_i`: every element is `p ⊗ 1 + q ⊗ x_i` for unique polynomials `p` and `q`. -/
theorem existsUnique_soergel_eq_tmul_one_add_tmul_X (k : Type) [CommRing k] (n : ℕ)
    (i : Fin (n - 1)) (j : Fin n) (hj : j.1 = i.1) (t : (soergel k n i).carrier) :
    ∃! pq : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k,
      pq.1 ⊗ₜ[invariants k n i] 1 + pq.2 ⊗ₜ[invariants k n i] MvPolynomial.X j = t := by
  have hlo : j = lo n i := Fin.ext hj
  subst hlo
  exact BimoduleTests.existsUnique_tmul_one_add_tmul_X k n i t

/-- The differential of the complex `(B_i → R(1))` of a crossing multiplies the two factors of
`B_i`. -/
theorem positiveEH_d_tmul (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (f g h : MvPolynomial (Fin n) k) :
    (positiveEH k n i).d (f ⊗ₜ[invariants k n i] g, h) = (0, f * g) := by
  change ((0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
    mulMap k n i (f ⊗ₜ[invariants k n i] g) +
      (((1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k)) = _
  rw [smul_zero, add_zero, mulMap_tmul]
  rfl

/-- The complex of a positive crossing is not contractible: the element `x_i ⊗ 1 - 1 ⊗ x_i` of
`B_i`, of bidegree `(1, 0)`, is a cocycle and not a coboundary. -/
theorem positiveEH_cocycle (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) (i : Fin (n - 1))
    (j : Fin n) (hj : j.1 = i.1) :
    (positiveEH k n i).d
        (MvPolynomial.X j ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) -
          (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] MvPolynomial.X j,
          (0 : MvPolynomial (Fin n) k)) = 0 ∧
      (MvPolynomial.X j ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) -
          (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] MvPolynomial.X j,
          (0 : MvPolynomial (Fin n) k)) ∈ (positiveEH k n i).piece 1 0 ∧
      ∀ m : (positiveEH k n i).carrier, (positiveEH k n i).d m ≠
        (MvPolynomial.X j ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) -
          (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] MvPolynomial.X j,
          (0 : MvPolynomial (Fin n) k)) := by
  have hlo : j = lo n i := Fin.ext hj
  subst hlo
  have hd : ∀ (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
      (f : MvPolynomial (Fin n) k), (positiveEH k n i).d (t, f) = (0, mulMap k n i t) := by
    intro t f
    change ((0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
      mulMap k n i t + (((1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k)) = _
    rw [smul_zero, add_zero]
    rfl
  have hz : mulMap k n i
      (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) -
        (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] MvPolynomial.X (lo n i)) = 0 := by
    rw [map_sub, mulMap_tmul, mulMap_tmul, mul_one, one_mul, sub_self]
  refine ⟨?_, ⟨?_, zero_mem _⟩, ?_⟩
  · exact (hd _ _).trans (Prod.ext rfl hz)
  · refine sub_mem ?_ ?_
    · have h1 := BimoduleTests.tmul_mem_soergel_piece k n i (X_mem_polyPiece k n (lo n i))
        (one_mem_polyPiece k n)
      rwa [show (2 : ℤ) + 0 - 1 = 1 by norm_num] at h1
    · have h1 := BimoduleTests.tmul_mem_soergel_piece k n i (one_mem_polyPiece k n)
        (X_mem_polyPiece k n (lo n i))
      rwa [show (0 : ℤ) + 2 - 1 = 1 by norm_num] at h1
  · rintro ⟨t, f⟩ h
    have h1 := congrArg Prod.fst ((hd t f).symm.trans h)
    exact BimoduleTests.X_lo_tmul_one_ne k n i (sub_eq_zero.mp h1.symm)

/-- The Rouquier complexes of the one-letter words are the complexes of the crossings, tensored
over the polynomial ring with `R`, and the complexes of a crossing and of its inverse cancel: the
tensor product over the polynomial ring of `B_i → R(1)`, `R(-1) → B_i` and `R` is homotopy
equivalent to `R`. -/
theorem rouquierEH_crossing (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    rouquierEH k n [(i, true)] = (positiveEH k n i).tensor (regular k n) ∧
      rouquierEH k n [(i, false)] = (negativeEH k n i).tensor (regular k n) ∧
      rouquierEH k n [(i, true), (i, false)] =
        (positiveEH k n i).tensor ((negativeEH k n i).tensor (regular k n)) ∧
      (rouquierEH k n [(i, true), (i, false)]).HomotopyEquivalent (regular k n) :=
  ⟨rfl, rfl, rfl, homotopyEquivalent_rouquierEH_of_mk_eq k n [(i, true), (i, false)] []
    (congrArg (Braid.BraidGroup.mk n)
      (Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []) (x := i) (b := true))))⟩

/-- The Rouquier complex of a product of two braid words is the tensor product over the polynomial
ring of their Rouquier complexes, up to homotopy equivalence: `F(β β') = F(β) F(β')`. -/
theorem rouquierEH_append (k : Type) [CommRing k] (n : ℕ) (w w' : List (Fin (n - 1) × Bool)) :
    (rouquierEH k n (w ++ w')).HomotopyEquivalent
      ((rouquierEH k n w).tensor (rouquierEH k n w')) := by
  refine BimoduleComplex.HtpyEquiv.homotopyEquivalent ?_
  induction w with
  | nil => exact (BimoduleComplex.HtpyEquiv.leftUnit (M := rouquierEH k n w')).symm
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · exact ((BimoduleComplex.HtpyEquiv.refl (negativeEH k n i)).tensor ih).trans
        (BimoduleComplex.HtpyEquiv.assoc (M := negativeEH k n i) (N := rouquierEH k n w)
          (P := rouquierEH k n w')).symm
    · exact ((BimoduleComplex.HtpyEquiv.refl (positiveEH k n i)).tensor ih).trans
        (BimoduleComplex.HtpyEquiv.assoc (M := positiveEH k n i) (N := rouquierEH k n w)
          (P := rouquierEH k n w')).symm

end Examples

end Soergel
