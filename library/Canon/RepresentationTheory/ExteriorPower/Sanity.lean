/-
Tests for the exterior powers of a finite-dimensional representation.
-/
import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Canon.Lemmas.PolynomialRep.Basic
import Canon.RepresentationTheory.ExteriorPower
import Canon.RepresentationTheory.PolynomialRep
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible

namespace FDRep

section

universe u v

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- An element acts on a wedge of `r` vectors by acting on each of them. -/
theorem exteriorPower_ρ_ιMulti (V : FDRep k G) (r : ℕ) (g : G) (a : Fin r → V) :
    (V.exteriorPower r).ρ g (_root_.exteriorPower.ιMulti k r a) =
      _root_.exteriorPower.ιMulti k r fun i => V.ρ g (a i) :=
  _root_.exteriorPower.map_apply_ιMulti (V.ρ g) a

/-- The dimension of the `r`-th exterior power is the binomial coefficient of the dimension
and `r`. -/
theorem finrank_exteriorPower (V : FDRep k G) (r : ℕ) :
    Module.finrank k (V.exteriorPower r) = (Module.finrank k V).choose r :=
  _root_.exteriorPower.finrank_eq (R := k) (M := V) (n := r)

/-- The exterior square of a representation of dimension `d` has dimension `d (d - 1) / 2`. -/
theorem finrank_exteriorPower_two (V : FDRep k G) :
    Module.finrank k (V.exteriorPower 2) =
      Module.finrank k V * (Module.finrank k V - 1) / 2 := by
  rw [finrank_exteriorPower, Nat.choose_two_right]

/-- The exterior powers beyond the dimension vanish. -/
theorem finrank_exteriorPower_of_lt (V : FDRep k G) {r : ℕ} (h : Module.finrank k V < r) :
    Module.finrank k (V.exteriorPower r) = 0 := by
  rw [finrank_exteriorPower, Nat.choose_eq_zero_of_lt h]

/-- The zeroth exterior power is a line with the trivial action. -/
theorem exteriorPower_zero_ρ (V : FDRep k G) (g : G) (x : V.exteriorPower 0) :
    (V.exteriorPower 0).ρ g x = x := by
  have h := _root_.exteriorPower.zeroEquiv_naturality (R := k) (V.ρ g)
  have hx := LinearMap.congr_fun h x
  exact (_root_.exteriorPower.zeroEquiv (R := k) (M := V)).injective hx

/-- The first exterior power is the representation itself: the canonical identification
commutes with the action. -/
theorem exteriorPower_one_ρ (V : FDRep k G) (g : G) (x : V.exteriorPower 1) :
    _root_.exteriorPower.oneEquiv (R := k) (M := V) ((V.exteriorPower 1).ρ g x) =
      V.ρ g (_root_.exteriorPower.oneEquiv (R := k) (M := V) x) :=
  LinearMap.congr_fun (_root_.exteriorPower.oneEquiv_naturality (R := k) (V.ρ g)) x

end

/-! ### The top exterior power and the tensor square -/

section

universe u v

open CategoryTheory MonoidalCategory TensorProduct

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- On the top exterior power of a representation every element acts by the determinant of
its action on the representation. -/
theorem exteriorPower_finrank_ρ (V : FDRep k G) (g : G) :
    (V.exteriorPower (Module.finrank k V)).ρ g = LinearMap.det (V.ρ g) • LinearMap.id :=
  _root_.exteriorPower.map_finrank_eq_det_smul (V.ρ g)

/-- The exterior square is the antisymmetrisation of the tensor square: the map
`v ⊗ w ↦ v ∧ w` is a surjective morphism of representations from `V ⊗ V` onto the exterior
square of `V`. -/
theorem exists_hom_tensor_exteriorPower_two (V : FDRep k G) :
    ∃ f : (V ⊗ V : FDRep k G) ⟶ V.exteriorPower 2, Function.Surjective f.hom.hom.hom ∧
      ∀ v w : V, f.hom.hom.hom (v ⊗ₜ[k] w) = _root_.exteriorPower.ιMulti k 2 ![v, w] := by
  let m := (_root_.exteriorPower.ιMulti k 2 (M := V)).toMultilinearMap
  have hswap : ∀ v w : V, m ![v, w] = - m ![w, v] := by
    intro v w
    have h := (_root_.exteriorPower.ιMulti k 2 (M := V)).map_swap ![w, v]
      (show (0 : Fin 2) ≠ 1 by decide)
    have hcomp : (![w, v] : Fin 2 → V) ∘ Equiv.swap (0 : Fin 2) 1 = ![v, w] := by
      ext i
      fin_cases i <;> rfl
    rw [hcomp] at h
    exact h
  have hadd : ∀ v v' w : V, m ![v + v', w] = m ![v, w] + m ![v', w] :=
    fun v v' w => m.cons_add ![w] v v'
  have hsmul : ∀ (c : k) (v w : V), m ![c • v, w] = c • m ![v, w] :=
    fun c v w => m.cons_smul ![w] c v
  let B : V →ₗ[k] V →ₗ[k] ⋀[k]^2 V :=
    LinearMap.mk₂ k (fun v w => m ![v, w]) hadd hsmul
      (fun v w w' => by rw [hswap v (w + w'), hadd, neg_add, ← hswap, ← hswap])
      (fun c v w => by rw [hswap v (c • w), hsmul, hswap w v, smul_neg, neg_neg])
  let f : V ⊗[k] V →ₗ[k] ⋀[k]^2 V := TensorProduct.lift B
  have hf : ∀ v w : V, f (v ⊗ₜ[k] w) = _root_.exteriorPower.ιMulti k 2 ![v, w] :=
    fun v w => TensorProduct.lift.tmul v w
  have hcomm : ∀ (g : G) (x : V ⊗[k] V),
      f (TensorProduct.map (V.ρ g) (V.ρ g) x) = _root_.exteriorPower.map 2 (V.ρ g) (f x) := by
    intro g x
    refine LinearMap.congr_fun (f := f ∘ₗ TensorProduct.map (V.ρ g) (V.ρ g))
      (g := _root_.exteriorPower.map 2 (V.ρ g) ∘ₗ f) (TensorProduct.ext' fun v w => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, hf, hf,
      _root_.exteriorPower.map_apply_ιMulti]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← _root_.exteriorPower.ιMulti_span k 2 V]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    refine ⟨a 0 ⊗ₜ[k] a 1, ?_⟩
    rw [hf]
    congr 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨F, hF⟩ := PolynomialRep.exists_fdRep_hom (V := (V ⊗ V : FDRep k G))
    (W := V.exteriorPower 2) f fun g x => hcomm g x
  exact ⟨F, by rw [hF]; exact hsurj, fun v w => by rw [hF]; exact hf v w⟩

/-- The exterior power is the full antisymmetrisation of the tensor power: the linear map
`v₁ ⊗ ⋯ ⊗ v_r ↦ v₁ ∧ ⋯ ∧ v_r` from the `r`-th tensor power of `V` onto its `r`-th exterior
power is surjective and commutes with the action of `G`, an element acting on the tensor power
by acting on every factor. -/
theorem exists_linearMap_tensorPower_exteriorPower (V : FDRep k G) (r : ℕ) :
    ∃ f : (⨂[k]^r V) →ₗ[k] V.exteriorPower r, Function.Surjective f ∧
      (∀ v : Fin r → V, f (PiTensorProduct.tprod k v) = _root_.exteriorPower.ιMulti k r v) ∧
      ∀ (g : G) (x : ⨂[k]^r V),
        f (PiTensorProduct.map (fun _ => V.ρ g) x) = (V.exteriorPower r).ρ g (f x) := by
  let f : (⨂[k]^r V) →ₗ[k] ⋀[k]^r V :=
    PiTensorProduct.lift (_root_.exteriorPower.ιMulti k r (M := V)).toMultilinearMap
  have hf : ∀ v : Fin r → V, f (PiTensorProduct.tprod k v) = _root_.exteriorPower.ιMulti k r v :=
    fun v => PiTensorProduct.lift.tprod v
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← _root_.exteriorPower.ιMulti_span k r V]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨PiTensorProduct.tprod k v, hf v⟩
  have hcomm : ∀ (g : G) (x : ⨂[k]^r V),
      f (PiTensorProduct.map (fun _ => V.ρ g) x) = _root_.exteriorPower.map r (V.ρ g) (f x) := by
    intro g x
    refine LinearMap.congr_fun (f := f ∘ₗ PiTensorProduct.map fun _ => V.ρ g)
      (g := _root_.exteriorPower.map r (V.ρ g) ∘ₗ f) (PiTensorProduct.ext ?_) x
    refine MultilinearMap.ext fun v => ?_
    show f (PiTensorProduct.map (fun _ => V.ρ g) (PiTensorProduct.tprod k v)) =
      _root_.exteriorPower.map r (V.ρ g) (f (PiTensorProduct.tprod k v))
    rw [PiTensorProduct.map_tprod, hf, hf, _root_.exteriorPower.map_apply_ιMulti]
    rfl
  exact ⟨f, hsurj, hf, hcomm⟩

/-- The character of the exterior square: twice its value at `g` is the square of the
character of `V` at `g` minus the character of `V` at `g * g`. -/
theorem two_mul_character_exteriorPower_two (V : FDRep k G) (g : G) :
    2 * (V.exteriorPower 2).character g = V.character g ^ 2 - V.character (g * g) := by
  have h := _root_.exteriorPower.two_mul_trace_map_two (V.ρ g)
  have hmul : V.ρ (g * g) = V.ρ g ∘ₗ V.ρ g := map_mul V.ρ g g
  show 2 * LinearMap.trace k _ ((V.exteriorPower 2).ρ g) =
    LinearMap.trace k _ (V.ρ g) ^ 2 - LinearMap.trace k _ (V.ρ (g * g))
  rw [hmul]
  exact h

end

/-! ### The exterior square of the vector representation -/

section

universe u v

variable {k : Type u} [Field k] {G : Type v} [Monoid G] {n : Type} [Fintype n] [DecidableEq n]

/-- The exterior square of the vector representation of a monoid of `n × n` matrices has
dimension `n (n - 1) / 2`. -/
theorem finrank_exteriorPower_two_vector (ι : G →* Matrix n n k) :
    Module.finrank k ((vector ι).exteriorPower 2) = (Fintype.card n).choose 2 := by
  rw [finrank_exteriorPower]
  exact congrArg (fun d => d.choose 2) (Module.finrank_fintype_fun_eq_card (η := n) k)

/-- The exterior square of the vector representation of `O(3)` has dimension `3`. -/
theorem finrank_exteriorPower_two_vector_orthogonalGroup :
    Module.finrank ℂ ((vector (Matrix.orthogonalGroup (Fin 3) ℂ).subtype).exteriorPower 2) = 3 := by
  rw [finrank_exteriorPower_two_vector, Fintype.card_fin]
  rfl

/-- The exterior square of the vector representation of `Sp(2)`, of dimension `4`, has
dimension `6`. -/
theorem finrank_exteriorPower_two_vector_symplecticGroup :
    Module.finrank ℂ
      ((vector (Matrix.symplecticGroup (Fin 2) ℂ).subtype).exteriorPower 2) = 6 := by
  rw [finrank_exteriorPower_two_vector, Fintype.card_sum, Fintype.card_fin]
  rfl

/-- In the exterior square of the vector representation a matrix acts on the wedge of two
column vectors by multiplying each of them. -/
theorem exteriorPower_two_vector_ρ (ι : G →* Matrix n n k) (g : G) (a : Fin 2 → n → k) :
    ((vector ι).exteriorPower 2).ρ g (_root_.exteriorPower.ιMulti k 2 a) =
      _root_.exteriorPower.ιMulti k 2 fun i => (ι g).mulVec (a i) :=
  exteriorPower_ρ_ιMulti (vector ι) 2 g a

end

/-! ### Irreducibility for the orthogonal group -/

section

universe u

variable {k : Type u} [Field k]

/-- The exterior powers of the vector representation of the orthogonal group `O(N)`, in
degrees up to `N`, are irreducible over a field of characteristic not two: the
antisymmetrisation of the `r`-th tensor power of the vector representation is simple. -/
theorem isIrreducible_exteriorPower_vector_orthogonalGroup (h2 : (2 : k) ≠ 0) {N r : ℕ}
    (hr : r ≤ N) :
    Representation.IsIrreducible
      ((vector (Matrix.orthogonalGroup (Fin N) k).subtype).exteriorPower r).ρ := by
  have hnt : Nontrivial ((vector (Matrix.orthogonalGroup (Fin N) k).subtype).exteriorPower r) := by
    refine Module.nontrivial_of_finrank_pos (R := k) ?_
    show 0 < Module.finrank k (⋀[k]^r (Fin N → k))
    rw [_root_.exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact Nat.choose_pos hr
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · intro h
    obtain ⟨x, hx⟩ :=
      exists_ne (0 : (vector (Matrix.orthogonalGroup (Fin N) k).subtype).exteriorPower r)
    have hmem : x ∈ (⊤ : Subrepresentation
      ((vector (Matrix.orthogonalGroup (Fin N) k).subtype).exteriorPower r).ρ) := trivial
    rw [← h] at hmem
    exact hx hmem
  · rcases _root_.exteriorPower.eq_bot_or_eq_top_of_orthogonalGroup h2 r W.toSubmodule
      (fun A hA w hw => W.apply_mem_toSubmodule ⟨A, hA⟩ hw) with h | h
    · left
      exact Subrepresentation.toSubmodule_injective h
    · right
      exact Subrepresentation.toSubmodule_injective h

end

/-! ### The sign quotient of the tensor power -/

section SignQuotient

universe u v

open TensorProduct

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- When `2 ≠ 0`, a multilinear map that changes by the sign under a permutation of its arguments
is alternating. -/
theorem exists_alternatingMap_of_sign (h2 : (2 : k) ≠ 0) {V W : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {r : ℕ}
    (m : MultilinearMap k (fun _ : Fin r => V) W)
    (hm : ∀ (σ : Equiv.Perm (Fin r)) (v : Fin r → V),
      m (fun i => v (σ i)) = (Equiv.Perm.sign σ : ℤ) • m v) :
    ∃ a : V [⋀^Fin r]→ₗ[k] W, a.toMultilinearMap = m := by
  refine ⟨{ m with map_eq_zero_of_eq' := fun v i j hv hij => ?_ }, rfl⟩
  have h := hm (Equiv.swap i j) v
  have hfix : (fun l => v (Equiv.swap i j l)) = v := funext fun l => by
    rcases eq_or_ne l i with rfl | hi
    · rw [Equiv.swap_apply_left, hv]
    · rcases eq_or_ne l j with rfl | hj
      · rw [Equiv.swap_apply_right, hv]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [hfix, Equiv.Perm.sign_swap hij] at h
  have h' : (2 : k) • m v = 0 := by
    rw [two_smul]
    simpa using eq_neg_iff_add_eq_zero.1 (h.trans (by simp))
  exact (smul_eq_zero.1 h').resolve_left h2

/-- Permuting the factors of a wedge multiplies it by the sign, so the wedge map turns the
permutations of tensor factors into their signs. -/
theorem ιMulti_perm (V : FDRep k G) {r : ℕ} (σ : Equiv.Perm (Fin r)) (v : Fin r → V) :
    _root_.exteriorPower.ιMulti k r (fun i => v (σ i)) =
      (Equiv.Perm.sign σ : ℤ) • _root_.exteriorPower.ιMulti k r v :=
  (_root_.exteriorPower.ιMulti k r (M := V)).map_perm v σ

/-- For a vector space with `2 ≠ 0`, the kernel of the wedge map is spanned by the differences
between a permuted tensor and its signed multiple. -/
theorem ker_wedgeMap (h2 : (2 : k) ≠ 0) (M : Type u) [AddCommGroup M] [Module k M] (r : ℕ)
    (p : (⨂[k]^r M) →ₗ[k] ⋀[k]^r M)
    (hp : ∀ v : Fin r → M, p (PiTensorProduct.tprod k v) = _root_.exteriorPower.ιMulti k r v) :
    (∀ (σ : Equiv.Perm (Fin r)) (x : ⨂[k]^r M),
        p (PiTensorProduct.reindex k (fun _ => M) σ x) = (Equiv.Perm.sign σ : ℤ) • p x) ∧
      LinearMap.ker p = Submodule.span k
        {y | ∃ (σ : Equiv.Perm (Fin r)) (x : ⨂[k]^r M),
          y = PiTensorProduct.reindex k (fun _ => M) σ x - (Equiv.Perm.sign σ : ℤ) • x} := by
  have hsign : ∀ (σ : Equiv.Perm (Fin r)) (x : ⨂[k]^r M),
      p (PiTensorProduct.reindex k (fun _ => M) σ x) = (Equiv.Perm.sign σ : ℤ) • p x := by
    intro σ
    refine LinearMap.congr_fun (f := p ∘ₗ (PiTensorProduct.reindex k (fun _ => M) σ).toLinearMap)
      (g := (Equiv.Perm.sign σ : ℤ) • p) (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.smul_apply, PiTensorProduct.reindex_tprod]
    rw [hp, hp, ← Equiv.Perm.sign_symm σ]
    exact (_root_.exteriorPower.ιMulti k r (M := M)).map_perm v σ.symm
  refine ⟨hsign, le_antisymm ?_ ?_⟩
  · set N := Submodule.span k
      {y | ∃ (σ : Equiv.Perm (Fin r)) (x : ⨂[k]^r M),
        y = PiTensorProduct.reindex k (fun _ => M) σ x - (Equiv.Perm.sign σ : ℤ) • x}
    obtain ⟨a, ha⟩ := exists_alternatingMap_of_sign h2
      (N.mkQ.compMultilinearMap (PiTensorProduct.tprod k)) fun σ v => by
        have hmem : PiTensorProduct.reindex k (fun _ => M) σ.symm
            (PiTensorProduct.tprod k v) - (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.tprod k v
              ∈ N :=
          Submodule.subset_span ⟨σ.symm, _, by rw [Equiv.Perm.sign_symm]⟩
        rw [PiTensorProduct.reindex_tprod] at hmem
        show N.mkQ _ = (Equiv.Perm.sign σ : ℤ) • N.mkQ _
        rw [← map_zsmul]
        exact (Submodule.Quotient.eq N).2 hmem
    have key : (_root_.exteriorPower.alternatingMapLinearEquiv a) ∘ₗ p = N.mkQ := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply]
      rw [hp, _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      exact congrArg (fun m => m v) ha
    intro x hx
    refine (Submodule.Quotient.mk_eq_zero N).1 ?_
    rw [← Submodule.mkQ_apply, ← key, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]
  · refine Submodule.span_le.2 ?_
    rintro y ⟨σ, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, hsign, sub_self]

/-- Full antisymmetrisation: when `2 ≠ 0`, the exterior power is the largest quotient of the
tensor power on which permutations of the factors act by their sign. The wedge map is onto,
commutes with the action of `G`, and its kernel is spanned by the differences between a permuted
tensor and its signed multiple. -/
theorem exists_signQuotient (h2 : (2 : k) ≠ 0) (V : FDRep k G) (r : ℕ) :
    ∃ p : (⨂[k]^r V) →ₗ[k] V.exteriorPower r, Function.Surjective p ∧
      (∀ (g : G) (x : ⨂[k]^r V),
        p (PiTensorProduct.map (fun _ => V.ρ g) x) = (V.exteriorPower r).ρ g (p x)) ∧
      (∀ (σ : Equiv.Perm (Fin r)) (x : ⨂[k]^r V),
        p (PiTensorProduct.reindex k (fun _ => (V : Type u)) σ x) =
          (Equiv.Perm.sign σ : ℤ) • p x) ∧
      LinearMap.ker p = Submodule.span k
        {y | ∃ (σ : Equiv.Perm (Fin r)) (x : ⨂[k]^r V),
          y = PiTensorProduct.reindex k (fun _ => (V : Type u)) σ x -
            (Equiv.Perm.sign σ : ℤ) • x} := by
  obtain ⟨p, hsurj, hp, hg⟩ := exists_linearMap_tensorPower_exteriorPower V r
  exact ⟨p, hsurj, hg, ker_wedgeMap h2 (V : Type u) r p hp⟩

/-- When `2 ≠ 0`, an equivariant map out of the tensor power that turns permutations into signs
factors through exactly one morphism of representations out of the exterior power. -/
theorem existsUnique_hom_of_sign (h2 : (2 : k) ≠ 0) (V W : FDRep k G) (r : ℕ)
    (f : MultilinearMap k (fun _ : Fin r => (V : Type u)) W)
    (hσ : ∀ (σ : Equiv.Perm (Fin r)) (v : Fin r → V),
      f (fun i => v (σ i)) = (Equiv.Perm.sign σ : ℤ) • f v)
    (hg : ∀ (g : G) (v : Fin r → V), f (fun i => V.ρ g (v i)) = W.ρ g (f v)) :
    ∃! F : V.exteriorPower r ⟶ W,
      ∀ v : Fin r → V, F.hom.hom.hom (_root_.exteriorPower.ιMulti k r v) = f v := by
  obtain ⟨a, ha⟩ := exists_alternatingMap_of_sign h2 f hσ
  have hav : ∀ v, a v = f v := fun v => congrArg (fun m => m v) ha
  obtain ⟨F, hF⟩ := PolynomialRep.exists_fdRep_hom (V := V.exteriorPower r) (W := W)
    (_root_.exteriorPower.alternatingMapLinearEquiv a) fun g x => by
      refine LinearMap.congr_fun (f := (_root_.exteriorPower.alternatingMapLinearEquiv a) ∘ₗ
        _root_.exteriorPower.map r (V.ρ g))
        (g := W.ρ g ∘ₗ _root_.exteriorPower.alternatingMapLinearEquiv a)
        (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)) x
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
        _root_.exteriorPower.map_apply_ιMulti,
        _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, hav]
      exact hg g v
  have hFv : ∀ v : Fin r → V, F.hom.hom.hom (_root_.exteriorPower.ιMulti k r v) = f v :=
    fun v => by
      rw [hF]
      exact (_root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti a v).trans (hav v)
  refine ⟨F, hFv, fun F' hF' => ?_⟩
  refine Action.Hom.ext (CategoryTheory.InducedCategory.hom_ext (ModuleCat.hom_ext ?_))
  exact _root_.exteriorPower.linearMap_ext
    (AlternatingMap.ext fun v => (hF' v).trans (hFv v).symm)

/-- For a vector space in characteristic zero, the signed sum over all orders of the factors embeds
the exterior power in the tensor power, with image the antisymmetric tensors. -/
theorem toTensorPower_injective_range [CharZero k] (M : Type u) [AddCommGroup M] [Module k M]
    (r : ℕ) : Function.Injective (_root_.exteriorPower.toTensorPower k M r) ∧
      ∀ x : ⨂[k]^r M, x ∈ LinearMap.range (_root_.exteriorPower.toTensorPower k M r) ↔
        ∀ σ : Equiv.Perm (Fin r),
          PiTensorProduct.reindex k (fun _ => M) σ x = (Equiv.Perm.sign σ : ℤ) • x := by
  set e := _root_.exteriorPower.toTensorPower k M r
  have he : ∀ v : Fin r → M, e (_root_.exteriorPower.ιMulti k r v) =
      ∑ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.tprod k (fun i => v (σ i)) :=
    fun v => _root_.exteriorPower.toTensorPower_apply_ιMulti k v
  let p : (⨂[k]^r M) →ₗ[k] ⋀[k]^r M :=
    PiTensorProduct.lift (_root_.exteriorPower.ιMulti k r (M := M)).toMultilinearMap
  have hp : ∀ v : Fin r → M, p (PiTensorProduct.tprod k v) = _root_.exteriorPower.ιMulti k r v :=
    fun v => PiTensorProduct.lift.tprod v
  have hfact : (r.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  have hcard : Fintype.card (Equiv.Perm (Fin r)) = r.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hpe : ∀ x, p (e x) = (r.factorial : k) • x := by
    refine LinearMap.congr_fun (f := p ∘ₗ e) (g := (r.factorial : k) • LinearMap.id)
      (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_))
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    rw [he, map_sum, Finset.sum_congr rfl fun σ _ => show p _ =
        _root_.exteriorPower.ιMulti k r v by
      rw [map_zsmul, hp]
      refine (congrArg _ ((_root_.exteriorPower.ιMulti k r (M := M)).map_perm v σ)).trans ?_
      rw [Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul],
      Finset.sum_const, Finset.card_univ, hcard, Nat.cast_smul_eq_nsmul]
  have hep : ∀ x : ⨂[k]^r M, e (p x) = ∑ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.reindex k (fun _ => M) σ.symm x := by
    intro x
    refine (LinearMap.congr_fun (f := e ∘ₗ p) (g := ∑ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ : ℤ) • (PiTensorProduct.reindex k (fun _ => M) σ.symm).toLinearMap)
      (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)) x).trans (by simp)
    simp [hp, he]
  refine ⟨fun x y h => ?_, fun x => ⟨?_, fun hx => ?_⟩⟩
  · have h' := congrArg p h
    rw [hpe, hpe] at h'
    exact smul_right_injective _ hfact h'
  · rintro ⟨y, rfl⟩ τ
    refine LinearMap.congr_fun
      (f := (PiTensorProduct.reindex k (fun _ => M) τ).toLinearMap ∘ₗ e)
      (g := (Equiv.Perm.sign τ : ℤ) • e)
      (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)) y
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe]
    show _ = (Equiv.Perm.sign τ : ℤ) • e _
    rw [he v, map_sum]
    refine Eq.trans ?_ (map_sum (AddMonoidHom.mk' (fun z : ⨂[k]^r M => (Equiv.Perm.sign τ : ℤ) • z)
      fun a b => zsmul_add a b _) _ _).symm
    simp only [AddMonoidHom.mk'_apply]
    refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
    rw [map_zsmul, PiTensorProduct.reindex_tprod, Equiv.coe_mulRight, smul_smul,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, ← Units.val_mul, mul_left_comm,
      Int.units_mul_self, mul_one]
    rfl
  · refine ⟨(r.factorial : k)⁻¹ • p x, ?_⟩
    rw [map_smul, hep, Finset.sum_congr rfl fun σ _ => show _ = x by
      rw [hx σ.symm, Equiv.Perm.sign_symm, smul_smul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_smul], Finset.sum_const, Finset.card_univ, hcard,
      ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hfact]

/-- The signed sum over all orders commutes with the maps induced by a linear map. -/
theorem toTensorPower_map {M : Type u} [AddCommGroup M] [Module k M] (r : ℕ) (f : M →ₗ[k] M)
    (x : ⋀[k]^r M) :
    _root_.exteriorPower.toTensorPower k M r (_root_.exteriorPower.map r f x) =
      PiTensorProduct.map (fun _ => f) (_root_.exteriorPower.toTensorPower k M r x) := by
  refine LinearMap.congr_fun
    (f := _root_.exteriorPower.toTensorPower k M r ∘ₗ _root_.exteriorPower.map r f)
    (g := PiTensorProduct.map (fun _ => f) ∘ₗ _root_.exteriorPower.toTensorPower k M r)
    (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)) x
  simp [map_sum]

/-- In characteristic zero the exterior power is, as a representation, the space of antisymmetric
tensors: the signed sum over all orders of the factors embeds it in the tensor power, commuting
with the action of `G`, with image the tensors that every permutation multiplies by its sign. -/
theorem exists_equiv_antisymmetricTensors [CharZero k] (V : FDRep k G) (r : ℕ) :
    ∃ e : V.exteriorPower r →ₗ[k] ⨂[k]^r V, Function.Injective e ∧
      (∀ v : Fin r → V, e (_root_.exteriorPower.ιMulti k r v) =
        ∑ σ : Equiv.Perm (Fin r),
          (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.tprod k (fun i => v (σ i))) ∧
      (∀ (g : G) (x : V.exteriorPower r),
        e ((V.exteriorPower r).ρ g x) = PiTensorProduct.map (fun _ => V.ρ g) (e x)) ∧
      ∀ x : ⨂[k]^r V, x ∈ LinearMap.range e ↔ ∀ σ : Equiv.Perm (Fin r),
        PiTensorProduct.reindex k (fun _ => (V : Type u)) σ x = (Equiv.Perm.sign σ : ℤ) • x :=
  ⟨_root_.exteriorPower.toTensorPower k V r,
    (toTensorPower_injective_range (V : Type u) r).1,
    fun v => _root_.exteriorPower.toTensorPower_apply_ιMulti k v,
    fun g x => toTensorPower_map r (V.ρ g) x,
    (toTensorPower_injective_range (V : Type u) r).2⟩

end SignQuotient

/-! ### The exterior power of the symmetric monoidal category -/

section Monoidal

universe u v

open CategoryTheory MonoidalCategory TensorProduct Limits

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- The word `v₁ ⊗ (v₂ ⊗ ⋯ ⊗ (v_r ⊗ 1))` in the tensor power of a representation, as a multilinear
map. -/
noncomputable def tensorWord (V : FDRep k G) : (r : ℕ) →
    MultilinearMap k (fun _ : Fin r => (V : Type u)) ((tensorPow V r : FDRep k G) : Type u)
  | 0 => MultilinearMap.constOfIsEmpty k _ (1 : k)
  | r + 1 =>
    LinearMap.uncurryLeft
      { toFun := fun v => (TensorProduct.mk k (V : Type u)
          ((tensorPow V r : FDRep k G) : Type u) v).compMultilinearMap (tensorWord V r)
        map_add' := fun v v' => by
          ext w
          exact TensorProduct.add_tmul v v' _
        map_smul' := fun c v => by
          ext w
          rfl }

/-- The recursion of the words. -/
theorem tensorWord_succ (V : FDRep k G) (r : ℕ) (v : Fin (r + 1) → (V : Type u)) :
    tensorWord V (r + 1) v =
      ((v 0 ⊗ₜ[k] tensorWord V r (fun i => v i.succ) :
        (V : Type u) ⊗[k] ((tensorPow V r : FDRep k G) : Type u))) :=
  rfl

/-- The words span the tensor power. -/
theorem span_range_tensorWord (V : FDRep k G) (r : ℕ) :
    Submodule.span k (Set.range (tensorWord V r)) = ⊤ := by
  induction r with
  | zero =>
    rw [eq_top_iff]
    intro x _
    change k at x
    have : (x : k) = x • (1 : k) := (mul_one x).symm
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.elim0, rfl⟩)
  | succ r ih =>
    rw [eq_top_iff]
    intro x hx
    clear hx
    change (V : Type u) ⊗[k] ((tensorPow V r : FDRep k G) : Type u) at x
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ (ha) hb
    | tmul v y =>
      have hy : y ∈ Submodule.span k (Set.range (tensorWord V r)) := by rw [ih]; trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, rfl⟩ := hy
        refine Submodule.subset_span ⟨Fin.cons v w, ?_⟩
        simp only [tensorWord_succ, Fin.cons_zero, Fin.cons_succ]
        rfl
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ _ ha

/-- An element acts on a word letter by letter. -/
theorem ρ_tensorWord (V : FDRep k G) (r : ℕ) (g : G) (v : Fin r → (V : Type u)) :
    (tensorPow V r : FDRep k G).ρ g (tensorWord V r v) = tensorWord V r fun i => V.ρ g (v i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [tensorWord_succ, tensorWord_succ, ← ih]
    rfl

/-- The exchange of the factors `i` and `i + 1` exchanges the two letters of a word. -/
theorem tensorPowSwap_tensorWord (V : FDRep k G) :
    ∀ (r : ℕ) (i : Fin r) (v : Fin (r + 1) → (V : Type u)),
      (tensorPowSwap V (r + 1) i).hom.hom.hom (tensorWord V (r + 1) v) =
        tensorWord V (r + 1) fun l => v (Equiv.swap i.castSucc i.succ l) := by
  intro r
  induction r with
  | zero => exact fun i => i.elim0
  | succ r ih =>
    intro i v
    induction i using Fin.cases with
    | zero =>
      have h0 : (fun l : Fin r => v (Equiv.swap (Fin.castSucc (0 : Fin (r + 1)))
          (Fin.succ 0) l.succ.succ)) = fun l => v l.succ.succ := funext fun l => by
        rw [Fin.castSucc_zero, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun h => Fin.succ_ne_zero l (Fin.succ_injective _ h))]
      simp only [tensorWord_succ]
      rw [h0, Fin.castSucc_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rfl
    | succ i =>
      have h0 : Equiv.swap i.succ.castSucc i.succ.succ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have h1 : ∀ l : Fin (r + 1), Equiv.swap i.succ.castSucc i.succ.succ l.succ =
          (Equiv.swap i.castSucc i.succ l).succ := fun l => by
        rw [← Fin.succ_castSucc]
        exact (Fin.succ_injective _).map_swap _ _ _ |>.symm
      rw [tensorWord_succ V (r + 1), tensorWord_succ V (r + 1), h0]
      simp only [h1]
      rw [← ih i fun l => v l.succ]
      rfl

/-- A linear map out of a tensor power of a representation is determined by its values on the
words. -/
theorem ext_tensorWord (V : FDRep k G) {r : ℕ} {W : Type u} [AddCommGroup W] [Module k W]
    {f f' : ((tensorPow V r : FDRep k G) : Type u) →ₗ[k] W}
    (h : ∀ v, f (tensorWord V r v) = f' (tensorWord V r v)) : f = f' :=
  LinearMap.ext_on_range (span_range_tensorWord V r) h

/-- The wedge map on a tensor power of a representation, as a morphism. -/
theorem exists_hom_tensorPow_exteriorPower (V : FDRep k G) (r : ℕ) :
    ∃ P : (tensorPow V r : FDRep k G) ⟶ V.exteriorPower r, ∀ v : Fin r → (V : Type u),
      P.hom.hom.hom (tensorWord V r v) = _root_.exteriorPower.ιMulti k r v := by
  obtain ⟨f, hf⟩ : ∃ f : ((tensorPow V r : FDRep k G) : Type u) →ₗ[k] ⋀[k]^r (V : Type u),
      ∀ v, f (tensorWord V r v) = _root_.exteriorPower.ιMulti k r v := by
    induction r with
    | zero =>
      refine ⟨LinearMap.toSpanSingleton k _ (_root_.exteriorPower.ιMulti k 0 Fin.elim0),
        fun v => ?_⟩
      rw [show v = Fin.elim0 from funext fun i => i.elim0]
      exact one_smul k _
    | succ r ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨TensorProduct.lift
        (((_root_.exteriorPower.alternatingMapLinearEquiv).toLinearMap ∘ₗ
          (_root_.exteriorPower.ιMulti k (r + 1) (M := (V : Type u))).curryLeft).compl₂ f),
        fun v => ?_⟩
      rw [tensorWord_succ]
      refine (TensorProduct.lift.tmul _ _).trans ?_
      simp only [LinearMap.compl₂_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, hf, _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        AlternatingMap.curryLeft_apply_apply]
      exact congrArg _ (Fin.cons_self_tail v)
  obtain ⟨P, hP⟩ := PolynomialRep.exists_fdRep_hom (V := (tensorPow V r : FDRep k G))
    (W := V.exteriorPower r) f fun g x => by
      refine LinearMap.congr_fun (f := f ∘ₗ (tensorPow V r : FDRep k G).ρ g)
        (g := _root_.exteriorPower.map r (V.ρ g) ∘ₗ f) (ext_tensorWord V fun v => ?_) x
      simp only [LinearMap.coe_comp, Function.comp_apply]
      rw [ρ_tensorWord, hf, hf, _root_.exteriorPower.map_apply_ιMulti]
      rfl
  exact ⟨P, fun v => by rw [hP]; exact hf v⟩

/-- In a category of representations over a field with `2 ≠ 0`, the exterior power is the exterior
power of the symmetric monoidal category: the largest quotient of the tensor power that the
transpositions of neighbouring factors negate. -/
theorem nonempty_iso_monoidal_exteriorPower (h2 : (2 : k) ≠ 0) (V : FDRep k G) (r : ℕ) :
    Nonempty (MonoidalCategory.exteriorPower V r ≅ V.exteriorPower r) := by
  obtain ⟨P, hP⟩ := exists_hom_tensorPow_exteriorPower V r
  let φ := Sigma.desc fun i : Fin (r - 1) =>
    𝟙 (tensorPow V r : FDRep k G) + MonoidalCategory.tensorPowSwap V r i
  have hall : ∀ (σ : Equiv.Perm (Fin r)) (v : Fin r → (V : Type u)),
      (cokernel.π φ).hom.hom.hom (tensorWord V r fun l => v (σ l)) =
        (Equiv.Perm.sign σ : ℤ) • (cokernel.π φ).hom.hom.hom (tensorWord V r v) := by
    cases r with
    | zero =>
      intro σ v
      rw [Subsingleton.elim σ 1]
      simp
    | succ n =>
      have hadj : ∀ (i : Fin n) (v : Fin (n + 1) → (V : Type u)),
          (cokernel.π φ).hom.hom.hom
              (tensorWord V (n + 1) fun l => v (Equiv.swap i.castSucc i.succ l)) =
            -(cokernel.π φ).hom.hom.hom (tensorWord V (n + 1) v) := fun i v => by
        have hrel : (𝟙 (tensorPow V (n + 1) : FDRep k G) +
            MonoidalCategory.tensorPowSwap V (n + 1) i) ≫ cokernel.π φ = 0 := by
          rw [← Sigma.ι_desc (fun i : Fin n => 𝟙 (tensorPow V (n + 1) : FDRep k G) +
            MonoidalCategory.tensorPowSwap V (n + 1) i) i, Category.assoc]
          exact (congrArg (fun m => _ ≫ m) (cokernel.condition φ)).trans comp_zero
        have h := congrArg (fun m => m.hom.hom.hom (tensorWord V (n + 1) v)) hrel
        rw [← tensorPowSwap_tensorWord V n i v, eq_neg_iff_add_eq_zero]
        refine (add_comm _ _).trans ?_
        exact ((map_add (cokernel.π φ).hom.hom.hom _ _).symm).trans h
      intro σ
      have hσ : σ ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction hσ using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        intro v
        refine (hadj i v).trans ?_
        simp [Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne]
      | one => intro v; simp
      | mul x y _ _ hx hy =>
        intro v
        refine (hy fun l => v (x l)).trans ?_
        rw [hx v, smul_smul, ← Units.val_mul, mul_comm, ← Equiv.Perm.sign_mul]
  obtain ⟨a, ha'⟩ := exists_alternatingMap_of_sign h2
    ((cokernel.π φ).hom.hom.hom.compMultilinearMap (tensorWord V r)) hall
  have ha : ∀ v, a v = (cokernel.π φ).hom.hom.hom (tensorWord V r v) :=
    fun v => congrArg (fun m => m v) ha'
  let Q := _root_.exteriorPower.alternatingMapLinearEquiv a
  have hQ : ∀ v, Q (_root_.exteriorPower.ιMulti k r v) =
      (cokernel.π φ).hom.hom.hom (tensorWord V r v) := fun v =>
    (_root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti a v).trans (ha v)
  obtain ⟨R, hR⟩ := PolynomialRep.exists_fdRep_hom (V := V.exteriorPower r)
    (W := (cokernel φ : FDRep k G)) Q fun g x => by
      refine LinearMap.congr_fun (f := Q ∘ₗ _root_.exteriorPower.map r (V.ρ g))
        (g := (cokernel φ : FDRep k G).ρ g ∘ₗ Q)
        (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)) x
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
        _root_.exteriorPower.map_apply_ιMulti]
      rw [hQ, hQ]
      refine (congrArg _ (ρ_tensorWord V r g v)).symm.trans ?_
      exact PolynomialRep.fdRep_hom_apply_ρ (cokernel.π φ) g _
  have hφP : φ ≫ P = 0 := Sigma.hom_ext _ _ fun i => by
    rw [Sigma.ι_desc_assoc, comp_zero]
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext (ext_tensorWord V fun v => ?_)))
    cases r with
    | zero => exact i.elim0
    | succ n =>
      show P.hom.hom.hom (tensorWord V (n + 1) v +
        (MonoidalCategory.tensorPowSwap V (n + 1) i).hom.hom.hom (tensorWord V (n + 1) v)) = 0
      rw [tensorPowSwap_tensorWord, map_add, hP, hP]
      exact (_root_.exteriorPower.ιMulti k (n + 1) (M := (V : Type u))).map_add_swap v
        (Fin.castSucc_lt_succ (i := i)).ne
  refine ⟨(⟨cokernel.desc φ P hφP, R, ?_, ?_⟩ : cokernel φ ≅ V.exteriorPower r)⟩
  · refine (cancel_epi (cokernel.π φ)).1 ?_
    rw [cokernel.π_desc_assoc, Category.comp_id]
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext (ext_tensorWord V fun v => ?_)))
    show R.hom.hom.hom (P.hom.hom.hom _) = _
    rw [hP, hR]
    exact hQ v
  · refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext
      (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_))))
    show (cokernel.desc φ P hφP).hom.hom.hom (R.hom.hom.hom _) =
      _root_.exteriorPower.ιMulti k r v
    rw [hR]
    refine (congrArg _ (hQ v)).trans ?_
    exact (LinearMap.congr_fun (congrArg (fun m => m.hom.hom.hom) (cokernel.π_desc φ P hφP))
      (tensorWord V r v)).trans (hP v)

end Monoidal

/-! ### Characteristic two -/

section CharTwo

open TensorProduct

/-- In characteristic two the convention matters: the sign is trivial, so the multiplication
`k × k → k` of the trivial line turns every permutation into its sign and is not zero, while the
exterior square of the line vanishes. -/
theorem exteriorPower_two_line_of_two_eq_zero {k : Type} [Field k] (h2 : (2 : k) = 0) :
    Module.finrank k ((FDRep.of (G := Unit) (V := k)
        (1 : Representation k Unit k)).exteriorPower 2) = 0 ∧
      ∃ f : MultilinearMap k (fun _ : Fin 2 => k) k, f ≠ 0 ∧
        ∀ (σ : Equiv.Perm (Fin 2)) (v : Fin 2 → k),
          f (fun i => v (σ i)) = (Equiv.Perm.sign σ : ℤ) • f v := by
  refine ⟨finrank_exteriorPower_of_lt (FDRep.of (G := Unit) (V := k)
      (1 : Representation k Unit k)) ?_, MultilinearMap.mkPiAlgebra k (Fin 2) k,
    fun h => ?_, fun σ v => ?_⟩
  · show Module.finrank k k < 2
    rw [Module.finrank_self]
    omega
  · simpa using congrArg (fun f => f fun _ => (1 : k)) h
  · rw [MultilinearMap.mkPiAlgebra_apply, MultilinearMap.mkPiAlgebra_apply,
      Equiv.prod_comp σ v]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · simp
    · rw [Units.val_neg, Units.val_one, neg_one_zsmul, eq_neg_iff_add_eq_zero, ← two_mul, h2,
        zero_mul]

end CharTwo

/-! ### The exterior square of the vector representation of the symplectic group -/

section Symplectic

open Matrix

universe u

variable {k : Type u} [Field k]

/-- The symplectic form gives a nonzero functional on the exterior square of the vector
representation of `Sp(2N)`, `N ≥ 1`, that the group fixes: the trivial representation is a
quotient of it. -/
theorem exists_invariant_functional_exteriorPower_two_vector_symplecticGroup {N : ℕ} (hN : 0 < N) :
    ∃ φ : (vector (Matrix.symplecticGroup (Fin N) k).subtype).exteriorPower 2 →ₗ[k] k,
      φ ≠ 0 ∧ ∀ (g : Matrix.symplecticGroup (Fin N) k) x,
        φ (((vector (Matrix.symplecticGroup (Fin N) k).subtype).exteriorPower 2).ρ g x) = φ x := by
  let f : Fin N → ⋀[k]^2 (Fin N ⊕ Fin N → k) →ₗ[k] k := fun i =>
    _root_.exteriorPower.pairingDual k (Fin N ⊕ Fin N → k) 2
      (_root_.exteriorPower.ιMulti k 2
        ![LinearMap.proj (Sum.inl i), LinearMap.proj (Sum.inr i)])
  let φ : ⋀[k]^2 (Fin N ⊕ Fin N → k) →ₗ[k] k := ∑ i, f i
  have hφ : ∀ a : Fin 2 → Fin N ⊕ Fin N → k, φ (_root_.exteriorPower.ιMulti k 2 a) =
      -(a 0 ⬝ᵥ (J (Fin N) k *ᵥ a 1)) := by
    intro a
    simp [φ, f, J, Matrix.det_fin_two, dotProduct, Fintype.sum_sum_type, Finset.sum_sub_distrib,
      Matrix.mulVec, Matrix.one_apply]
    ring
  refine ⟨φ, fun h => ?_, fun g => ?_⟩
  · have h' := LinearMap.congr_fun h (_root_.exteriorPower.ιMulti k 2
      ![Pi.single (Sum.inl ⟨0, hN⟩) 1, Pi.single (Sum.inr ⟨0, hN⟩) 1])
    have h'' := (hφ _).symm.trans h'
    simp [J] at h''
    change (1 : k) = 0 at h''
    exact one_ne_zero h''
  · have key : ∀ x : ⋀[k]^2 (Fin N ⊕ Fin N → k), φ (_root_.exteriorPower.map 2
        (Matrix.toLinAlgEquiv' (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) k)) x) = φ x := by
      refine LinearMap.congr_fun (f := φ ∘ₗ _root_.exteriorPower.map 2
        (Matrix.toLinAlgEquiv' (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) k))) (g := φ)
        (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun a => ?_))
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
        _root_.exteriorPower.map_apply_ιMulti]
      refine (hφ _).trans ((congrArg Neg.neg ?_).trans (hφ a).symm)
      simp only [Function.comp_apply, Matrix.toLinAlgEquiv'_apply]
      rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc, SymplecticGroup.mem_iff'.1 g.2]
    exact key


/-- Unlike the orthogonal case, the exterior square of the vector representation of `Sp(4)` is
not irreducible: the kernel of the invariant functional is a subrepresentation. -/
theorem not_isIrreducible_exteriorPower_two_vector_symplecticGroup :
    ¬ Representation.IsIrreducible
      ((vector (Matrix.symplecticGroup (Fin 2) k).subtype).exteriorPower 2).ρ := by
  obtain ⟨φ, h0, hφ⟩ :=
    exists_invariant_functional_exteriorPower_two_vector_symplecticGroup (k := k) (N := 2) two_pos
  intro hirr
  let W : Subrepresentation
      ((vector (Matrix.symplecticGroup (Fin 2) k).subtype).exteriorPower 2).ρ :=
    { toSubmodule := LinearMap.ker φ
      apply_mem_toSubmodule := fun g x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [hφ g x, hx] }
  rcases hirr.eq_bot_or_eq_top W with h | h
  · have h' : LinearMap.ker φ = ⊥ := congrArg Subrepresentation.toSubmodule h
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 h')
    rw [Module.finrank_self] at hle
    have h6 : Module.finrank k
        ((vector (Matrix.symplecticGroup (Fin 2) k).subtype).exteriorPower 2) = 6 := by
      rw [finrank_exteriorPower_two_vector, Fintype.card_sum, Fintype.card_fin]
      rfl
    omega
  · exact h0 (LinearMap.ker_eq_top.1 (congrArg Subrepresentation.toSubmodule h))

end Symplectic

end FDRep
