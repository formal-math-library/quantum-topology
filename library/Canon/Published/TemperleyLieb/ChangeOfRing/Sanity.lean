/-
Tests for the change of coefficients in the Temperley–Lieb algebras.
-/
import Canon.Lemmas.TemperleyLieb.GeneratorAlgebra
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Published.TemperleyLieb.ChangeOfRing
import Mathlib

/-!
# Tests for the change of coefficients

* Diagrams go to diagrams, generators to generators and scalars to their images; these values
  determine the homomorphism.
* The algebra over the new ring is the extension of scalars: it has the universal property.
* Changes of coefficients compose, and the identity changes nothing.
* Over the polynomials in the loop value, the value at `2` sends the product of the variable and a
  generator to twice the generator.
* Without the condition on the loop values there is no such homomorphism from two strands on.
-/

namespace Published.TemperleyLieb

namespace ChangeOfRingSanity

open TemperleyLiebB

universe u v w

variable {k : Type u} [CommRing k] {k' : Type v} [CommRing k'] {δ : k} {τ : k'}

/-- Value. A diagram is sent to the same diagram. -/
theorem mapCoefficients_basis (φ : k →+* k') (h : φ δ = τ) {n : ℕ} (D : Diagram n n) :
    mapCoefficients φ h n (TL.basis k δ n D) = TL.basis k' τ n D := by
  rw [TL.basis_apply, TL.basis_apply]
  exact (Finsupp.mapRange_single (hf := φ.map_zero)).trans (congrArg _ φ.map_one)

/-- Value. A generator is sent to the generator with the same index. -/
theorem mapCoefficients_gen (φ : k →+* k') (h : φ δ = τ) {n : ℕ} (i : ℕ) (hi : i + 1 < n) :
    mapCoefficients φ h n (TL.gen k δ i hi) = TL.gen k' τ i hi :=
  mapCoefficients_basis φ h _

/-- Property. Scalars are carried along. -/
theorem mapCoefficients_smul (φ : k →+* k') (h : φ δ = τ) {n : ℕ} (c : k) (x : TL k δ n) :
    mapCoefficients φ h n (c • x) = φ c • mapCoefficients φ h n x :=
  Finsupp.mapRange_smul' (M := k) (N := k') (hf := φ.map_zero) c (φ c) x (φ.map_mul c)

/-- Two semilinear ring homomorphisms on a Temperley–Lieb algebra which agree on the generators are
equal. -/
theorem ringHom_ext {A : Type w} [Ring A] [Algebra k' A] (φ : k →+* k') {n : ℕ}
    {f g : TL k δ n →+* A} (hf : ∀ c x, f (c • x) = φ c • f x) (hg : ∀ c x, g (c • x) = φ c • g x)
    (h : ∀ (i : ℕ) (hi : i + 1 < n), f (TL.gen k δ i hi) = g (TL.gen k δ i hi)) : f = g := by
  ext x
  have hx : x ∈ Algebra.adjoin k {x : TL k δ n | ∃ (i : ℕ) (hi : i + 1 < n),
      x = TL.gen k δ i hi} := by
    rw [TL.adjoin_gen_eq_top]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i hi
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, hf, hg, map_one, map_one]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- Property. The change of coefficients is the only ring homomorphism which carries scalars along
and sends every generator to the generator with the same index. -/
theorem eq_mapCoefficients (φ : k →+* k') (h : φ δ = τ) {n : ℕ} (f : TL k δ n →+* TL k' τ n)
    (hf : ∀ c x, f (c • x) = φ c • f x)
    (hgen : ∀ (i : ℕ) (hi : i + 1 < n), f (TL.gen k δ i hi) = TL.gen k' τ i hi) :
    f = mapCoefficients φ h n :=
  ringHom_ext φ hf (mapCoefficients_smul φ h) fun i hi =>
    (hgen i hi).trans (mapCoefficients_gen φ h i hi).symm

/-- Property. The Temperley–Lieb algebra over the new ring is the extension of scalars of the old
one along the change of coefficients: it has the universal property. -/
theorem existsUnique_algHom (φ : k →+* k') (h : φ δ = τ) {n : ℕ} {A : Type w} [Ring A]
    [Algebra k' A] (f : TL k δ n →+* A) (hf : ∀ c x, f (c • x) = φ c • f x) :
    ∃! g : TL k' τ n →ₐ[k'] A, ∀ x, g (mapCoefficients φ h n x) = f x := by
  let a (i : ℕ) : A := if hi : i + 1 < n then f (TL.gen k δ i hi) else 0
  have ha (i : ℕ) (hi : i + 1 < n) : a i = f (TL.gen k δ i hi) := dif_pos hi
  obtain ⟨g, hg⟩ := TL.exists_algHom_of_relations (k := k') (δ := τ) (n := n) a
    (fun i hi => by rw [ha i hi, ← map_mul, TL.gen_mul_self, hf, h])
    (fun i j hi hj hij => by
      rw [ha i hi, ha j hj, ← map_mul, ← map_mul, TL.gen_mul_gen_mul_gen i j hi hj hij.symm])
    (fun i j hi hj hij => by rw [ha i hi, ha j hj, ← map_mul, ← map_mul,
      TL.gen_mul_gen_comm i j hj hij])
  refine ⟨g, fun x => ?_, fun g' hg' => ?_⟩
  · refine DFunLike.congr_fun (f := g.toRingHom.comp (mapCoefficients φ h n)) (ringHom_ext φ
      (fun c x => ?_) hf fun i hi => ?_) x
    · exact (congrArg g (mapCoefficients_smul φ h c x)).trans (map_smul g _ _)
    · exact (congrArg g (mapCoefficients_gen φ h i hi)).trans ((hg i hi).trans (ha i hi))
  · refine AlgHom.coe_ringHom_injective (ringHom_ext (RingHom.id k') (map_smul g') (map_smul g)
      fun i hi => ?_)
    refine Eq.trans ?_ ((hg i hi).trans (ha i hi)).symm
    exact (congrArg g' (mapCoefficients_gen φ h i hi)).symm.trans (hg' _)

/-- Property. The identity of the coefficients changes nothing. -/
theorem mapCoefficients_id {n : ℕ} :
    mapCoefficients (RingHom.id k) (rfl : RingHom.id k δ = δ) n = RingHom.id (TL k δ n) :=
  (eq_mapCoefficients _ _ _ (fun _ _ => rfl) fun _ _ => rfl).symm

/-- Property. Two changes of coefficients compose. -/
theorem mapCoefficients_comp {k'' : Type w} [CommRing k''] {σ : k''} (φ : k →+* k') (h : φ δ = τ)
    (ψ : k' →+* k'') (h' : ψ τ = σ) {n : ℕ} (x : TL k δ n) :
    mapCoefficients ψ h' n (mapCoefficients φ h n x) =
      mapCoefficients (ψ.comp φ) ((congrArg ψ h).trans h') n x := by
  refine DFunLike.congr_fun (f := (mapCoefficients ψ h' n).comp (mapCoefficients φ h n))
    (eq_mapCoefficients (ψ.comp φ) _ _ (fun c x => ?_) fun i hi => ?_) x
  · exact (congrArg _ (mapCoefficients_smul φ h c x)).trans (mapCoefficients_smul ψ h' _ _)
  · exact (congrArg _ (mapCoefficients_gen φ h i hi)).trans (mapCoefficients_gen ψ h' i hi)

/-- Value. On three strands over the polynomials in the loop value `X`, the value at `2` turns the
combination `X e + 3` of the first generator `e` and the unit into `2 e + 3`. -/
theorem mapCoefficients_eval :
    mapCoefficients (Polynomial.evalRingHom (2 : ℚ))
        ((congrFun (Polynomial.coe_evalRingHom _) _).trans Polynomial.eval_X) 3
        ((Polynomial.X : Polynomial ℚ) • TL.gen _ Polynomial.X 0 (Nat.lt_succ_of_lt one_lt_two) +
          3) =
      (2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_of_lt one_lt_two) + 3 := by
  rw [map_add, mapCoefficients_smul, mapCoefficients_gen, map_ofNat, Polynomial.coe_evalRingHom,
    Polynomial.eval_X]

/-- Non-example. On two strands a ring homomorphism which carries scalars along and fixes the
generator exists only when the loop value is carried to the loop value. -/
theorem loopValue_eq (φ : k →+* k') (f : TL k δ 2 →+* TL k' τ 2)
    (hf : ∀ c x, f (c • x) = φ c • f x)
    (hgen : f (TL.gen k δ 0 one_lt_two) = TL.gen k' τ 0 one_lt_two) : φ δ = τ := by
  have h := congrArg f (TL.gen_mul_self (k := k) (δ := δ) 0 one_lt_two)
  rw [map_mul, hf, hgen, TL.gen_mul_self] at h
  have h' := congrArg ((TL.basis k' τ 2).coord (Diagram.cupCap 0 one_lt_two)) h
  simpa [TL.gen] using h'.symm

end ChangeOfRingSanity

end Published.TemperleyLieb
