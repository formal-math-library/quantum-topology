/-
The tensor square of the embedding, the quasi R-matrix and the universal R-matrix.
-/
import Canon.Lemmas.FurtherTheory.ClusterRealisation.LogarithmFunction
import Canon.QuantumGroup.ClusterRealisation.Embedding
import Canon.QuantumGroup.ClusterRealisation.RMatrix
import Canon.StatementNotions.ClusterRealisation.LogExtension

/-!
# The universal R-matrix in an extension of the tensor square

The tensor square of `D_q(𝔟)` maps to the completion of `D_n ⊗ D_n` by that of the embedding, and
the quasi R-matrix is formed there.  The universal R-matrix is the product of the quasi R-matrix
and the Cartan factor, and the latter does not lie in the completion of `D_n ⊗ D_n`.  It lives in
the extension of the completion by an invertible element that conjugates `D_n ⊗ D_n` as it does.
Over `D_n ⊗ D_n` this element can be read as a function of the logarithms `H i` of the `K i ⊗ 1` and
`H' i` of the `1 ⊗ K' i`, and the Cartan factor is the element that is `q ^ (∑ c i j H i ⊗ H' j)`.

## Main definitions

* `QuantumGroup.ClusterRealisation.tensorEmbedding`: `ι ⊗ ι` with values in `D_n ⊗ D_n`.
* `QuantumGroup.ClusterRealisation.tensorSquareToCompletion`: the tensor square of `D_q(𝔟)` in the
  completion.
* `QuantumGroup.ClusterRealisation.quasiRMatrix`: the quasi R-matrix.
* `QuantumGroup.ClusterRealisation.CartanExtension`: the extension, with `ofCompletion`.
* `QuantumGroup.ClusterRealisation.cartanExponential`: the function of the logarithms.
* `QuantumGroup.ClusterRealisation.cartanFactor`: the Cartan factor.
* `QuantumGroup.ClusterRealisation.universalRImage`: the universal R-matrix.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Matrix Skein TensorProduct
open FurtherTheory.ClusterRealisation (apply_eq_cartanFunction existsUnique_realisation
  firstFactor_imageK secondFactor_imageK')
open StatementNotions.ClusterRealisation (LogExtension cartanFunction sum_inverseCartan)

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ}

/-- The two tensor factors of `D_n ⊗ D_n` commute. -/
theorem commute_firstFactor_secondFactor (x y : DiscTorus k v n) :
    Commute (firstFactor v x) (secondFactor v y) := by
  let B := QuantumTorus.basis v (quiverForm (discMatrix n))
  have hmem : ∀ z : DiscTorus k v n, z ∈ Submodule.span k (Set.range B) := fun z => by
    rw [B.span_eq]; exact Submodule.mem_top
  induction hmem x using Submodule.span_induction with
  | mem x hx =>
    induction hmem y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      show _ = _
      simp only [B, QuantumTorus.basis_apply, firstFactor, secondFactor, QuantumTorus.map_e,
        QuantumTorus.e_mul_e]
      rw [show firstExponent n a = Sum.elim a (0 : DiscVertex n → ℤ) from rfl,
        show secondExponent n b = Sum.elim (0 : DiscVertex n → ℤ) b from rfl, form_doubleMatrix,
        form_doubleMatrix, add_comm (Sum.elim a (0 : DiscVertex n → ℤ))]
      simp
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add _ _ _ _ h h' => rw [map_add]; exact h.add_right h'
    | smul c _ _ h => rw [map_smul]; exact h.smul_right c
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add _ _ _ _ h h' => rw [map_add]; exact h.add_left h'
  | smul c _ _ h => rw [map_smul]; exact h.smul_left c

/-- The tensor square `ι ⊗ ι` of a map `ι` of an algebra to `D_n`, with values in `D_n ⊗ D_n`: it
sends `x ⊗ y` to the product of `ι x` in the first factor and `ι y` in the second.

See more: schrader-shapiro-cluster-realization-u p.24
Convention: this is the tensor square `ι ⊗ ι` alone, which p.24 then composes with the comultiplication, here for any algebra map `ι`; the first factor is the disc at the left puncture, as in `inclusion`. -/
noncomputable def tensorEmbedding {A : Type*} [Ring A] [Algebra k A]
    (ι : A →ₐ[k] DiscTorus k v n) : A ⊗[k] A →ₐ[k] DoubleTorus k v n :=
  Algebra.TensorProduct.lift ((firstFactor v).comp ι) ((secondFactor v).comp ι)
    fun x y => commute_firstFactor_secondFactor v (ι x) (ι y)

/-- The tensor square `D_q(𝔟) ⊗ D_q(𝔟)` in its extension: the tensor square `ι ⊗ ι` of the
embedding, followed by the map to the completion of `D_n ⊗ D_n`.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: the extension of the tensor square that p.21 leaves open is taken to be `Completion`, of which the tensor square is a subalgebra by this map, injective for `q` no root of unity. -/
noncomputable def tensorSquareToCompletion (I : {I : k // I * I = -1}) :
    BorelDouble k (v ^ 2) n ⊗[k] BorelDouble k (v ^ 2) n →ₐ[k] Completion k v n :=
  (toCompletion v).comp (tensorEmbedding v (embedding v I).1)

/-- The quasi R-matrix `R̄` of `U_q(sl_(n+1))` in the extension of the tensor square of `D_q(𝔟)`
inside the completion of `D_n ⊗ D_n`: for the root vectors `E_α`, `F_α` of the generators `E i`,
`F i`, the product over the positive roots, in the normal ordering and from left to right, of
`Ψ^q(-E_α ⊗ F_α)`, with `q = v ^ 2`.  The tensor square is put there by the square of `signedHom`,
which exists over every field; for an `I` with `I * I = -1` the map `tensorSquareToCompletion v I`
gives the same element, as `E_α` and `F_α` scale by reciprocal factors.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: formed in the double `D_q(𝔟)`, on whose tensor square p.21 lets `Ad_R̄` act and of which `U_q` is the quotient by `K i K' i = 1`; the extension, left open on p.21, is the completion of `D_n ⊗ D_n`, the two `√(-1)` of p.13 read as `1`, `-1`; the normal ordering is p.27's; `q` is no root of unity, elsewhere the defaults of `dilogSeries` enter. -/
noncomputable def quasiRMatrix : Completion k v n :=
  ((normalOrdering n).map fun r => dilogSeries v (v ^ 2) (toCompletion v
    (tensorEmbedding v (signedHom v)
      (-(intervalRootVectorE (v ^ 2) (BorelDouble.E k (v ^ 2) n) r.1 r.2 ⊗ₜ[k]
        intervalRootVectorF (v ^ 2) (BorelDouble.F k (v ^ 2) n) r.1 r.2))))).prod

/-- The free algebra on the elements of the completion and the two symbols `true` for the Cartan
factor, `false` for its inverse. -/
abbrev CartanFree (k : Type*) [Field k] (v : kˣ) (n : ℕ) : Type _ :=
  FreeAlgebra k (Completion k v n ⊕ Bool)

/-- The relations of the extension by the Cartan factor: the completion keeps its algebra
structure, and the adjoined invertible element conjugates `D_n ⊗ D_n` as the Cartan factor
`q ^ (∑ c i j H i ⊗ H' j)` does, by `adCartan`.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: p.21 leaves the extension open; it is taken with generators and relations: those of the completion, and `Ad_𝒦` on `D_n ⊗ D_n`, to which p.21 extends it from `D_q(𝔟) ⊗ D_q(𝔟)`, imposed as the conjugation by the adjoined element; no extension to series is claimed, on p.21 or here. -/
inductive CartanRel : CartanFree k v n → CartanFree k v n → Prop
  /-- The completion keeps its sums. -/
  | add (a b) : CartanRel (FreeAlgebra.ι k (Sum.inl (a + b)))
      (FreeAlgebra.ι k (Sum.inl a) + FreeAlgebra.ι k (Sum.inl b))
  /-- The completion keeps its products. -/
  | mul (a b) : CartanRel (FreeAlgebra.ι k (Sum.inl (a * b)))
      (FreeAlgebra.ι k (Sum.inl a) * FreeAlgebra.ι k (Sum.inl b))
  /-- The completion keeps its scalars. -/
  | scalar (c) : CartanRel (FreeAlgebra.ι k (Sum.inl (algebraMap k (Completion k v n) c)))
      (algebraMap k (CartanFree k v n) c)
  /-- The Cartan factor times its inverse is `1`. -/
  | mul_inv : CartanRel (FreeAlgebra.ι k (Sum.inr true) * FreeAlgebra.ι k (Sum.inr false)) 1
  /-- The inverse times the Cartan factor is `1`. -/
  | inv_mul : CartanRel (FreeAlgebra.ι k (Sum.inr false) * FreeAlgebra.ι k (Sum.inr true)) 1
  /-- The Cartan factor conjugates `D_n ⊗ D_n` by `adCartan`. -/
  | conj (x) : CartanRel
      (FreeAlgebra.ι k (Sum.inr true) * FreeAlgebra.ι k (Sum.inl (toCompletion v x)))
      (FreeAlgebra.ι k (Sum.inl (toCompletion v (adCartan v x))) *
        FreeAlgebra.ι k (Sum.inr true))

/-- The extension of the completion of `D_n ⊗ D_n` in which the image of the universal R-matrix
lives: the algebra generated by the completion and an invertible element whose conjugation on
`D_n ⊗ D_n` is that of the Cartan factor `q ^ (∑ c i j H i ⊗ H' j)`.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: p.21 leaves the extension open: it is the universal one, by generators and relations, into which the completion embeds (`ofCompletion` is injective); `Ad_𝒦` is imposed on `D_n ⊗ D_n`, the algebra to which p.21 extends it as an automorphism; it has no extension to all series, and none is claimed on p.21 or here. -/
def CartanExtension (k : Type*) [Field k] (v : kˣ) (n : ℕ) : Type _ :=
  RingQuot (CartanRel (n := n) v)
deriving Ring, Algebra k

/-- The completion in its extension by the Cartan factor.

See more: schrader-shapiro-cluster-realization-u p.21 -/
noncomputable def ofCompletion : Completion k v n →ₐ[k] CartanExtension k v n :=
  let f (x : Completion k v n) : CartanExtension k v n :=
    RingQuot.mkAlgHom k (CartanRel v) (FreeAlgebra.ι k (Sum.inl x))
  have hc (c : k) : f (algebraMap k _ c) = algebraMap k _ c :=
    (RingQuot.mkAlgHom_rel k (CartanRel.scalar c)).trans (AlgHom.commutes _ c)
  { toFun := f
    map_one' := by simpa using hc 1
    map_mul' := fun a b => (RingQuot.mkAlgHom_rel k (CartanRel.mul a b)).trans (map_mul _ _ _)
    map_zero' := by simpa using hc 0
    map_add' := fun a b => (RingQuot.mkAlgHom_rel k (CartanRel.add a b)).trans (map_add _ _ _)
    commutes' := hc }

/-- The invertible element that the extension adjoins to the completion. -/
noncomputable def adjoinedUnit : (CartanExtension k v n)ˣ where
  val := RingQuot.mkAlgHom k (CartanRel v) (FreeAlgebra.ι k (Sum.inr true))
  inv := RingQuot.mkAlgHom k (CartanRel v) (FreeAlgebra.ι k (Sum.inr false))
  val_inv := (map_mul _ _ _).symm.trans
    ((RingQuot.mkAlgHom_rel k CartanRel.mul_inv).trans (map_one _))
  inv_val := (map_mul _ _ _).symm.trans
    ((RingQuot.mkAlgHom_rel k CartanRel.inv_mul).trans (map_one _))

/-- The adjoined element conjugates `D_n ⊗ D_n` by `adCartan`. -/
theorem adjoinedUnit_mul_ofCompletion (x : DoubleTorus k v n) :
    (adjoinedUnit v).val * ofCompletion v (toCompletion v x) =
      ofCompletion v (toCompletion v (adCartan v x)) * (adjoinedUnit v).val :=
  (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel k (CartanRel.conj x)).trans (map_mul _ _ _))

/-- The extension maps to every algebra over the completion in which an invertible element
conjugates `D_n ⊗ D_n` by `adCartan`. -/
theorem exists_algHom_cartanExtension {A : Type*} [Ring A] [Algebra k A]
    (f : Completion k v n →ₐ[k] A) {u : Aˣ}
    (h : ∀ x, u.val * f (toCompletion v x) = f (toCompletion v (adCartan v x)) * u.val) :
    ∃ φ : CartanExtension k v n →ₐ[k] A, φ.comp (ofCompletion v) = f ∧ φ (adjoinedUnit v).val = u := by
  let g : Completion k v n ⊕ Bool → A := Sum.elim f fun b => bif b then u.val else u⁻¹.val
  have hg : ∀ ⦃x y : CartanFree k v n⦄, CartanRel v x y →
      FreeAlgebra.lift k g x = FreeAlgebra.lift k g y := fun x y r => by
    cases r <;> simp [g, h]
  have hφ : ∀ a, RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, hg⟩
      (RingQuot.mkAlgHom k (CartanRel v) (FreeAlgebra.ι k a)) = g a := fun a =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply g _)
  exact ⟨_, AlgHom.ext fun x => hφ (.inl x), hφ (.inr true)⟩

/-- The extension of `D_n ⊗ D_n` by the functions of the logarithms of the `K i ⊗ 1` and the
`1 ⊗ K' i`. -/
abbrev LogTorus (k : Type*) [Field k] (v : kˣ) (n : ℕ) : Type _ :=
  LogExtension (v ^ 2) (fun i : Fin n => firstFactor v (imageK v i))
    fun i => secondFactor v (imageK' v i)

/-- The logarithm `H i` of `K i ⊗ 1 = q ^ H i`, with `q = v ^ 2`: a function with integer values. -/
def logarithmK (i : Fin n) : {H : (Fin n → ℤ) × (Fin n → ℤ) → ℤ //
    (LogExtension.of _ _ _ (firstFactor v (imageK v i)) : LogTorus k v n) =
      LogExtension.ofFun _ _ _ fun h => (((v ^ 2) ^ H h : kˣ) : k)} :=
  ⟨fun h => (CartanMatrix.A n *ᵥ h.1) i, RingQuot.mkAlgHom_rel k (.exp i)⟩

/-- The logarithm `H' i` of `1 ⊗ K' i = q ^ H' i`, with `q = v ^ 2`: a function with integer
values. -/
def logarithmK' (i : Fin n) : {H' : (Fin n → ℤ) × (Fin n → ℤ) → ℤ //
    (LogExtension.of _ _ _ (secondFactor v (imageK' v i)) : LogTorus k v n) =
      LogExtension.ofFun _ _ _ fun h => (((v ^ 2) ^ H' h : kˣ) : k)} :=
  ⟨fun h => (CartanMatrix.A n *ᵥ h.2) i, RingQuot.mkAlgHom_rel k (.exp' i)⟩

/-- The function `q ^ (∑ c i j H i ⊗ H' j)` of the logarithms, where `(c i j)` is the inverse of the
Cartan matrix.  Their values lie in the root lattice, where the exponent is an integer. -/
noncomputable def cartanExponential (n : ℕ) : LogTorus k v n :=
  LogExtension.ofFun _ _ _ fun h => (((v ^ 2) ^ ⌊∑ i, ∑ j,
    inverseCartan n i j * ((logarithmK v i).1 h : ℚ) * ((logarithmK' v j).1 h : ℚ)⌋ : kˣ) : k)

/-- The algebra that `D_n ⊗ D_n`, the adjoined element and its inverse generate. -/
noncomputable def extendedTorus (n : ℕ) : Subalgebra k (CartanExtension k v n) :=
  Algebra.adjoin k (Set.range ((ofCompletion v).comp (toCompletion v)) ∪
    {(adjoinedUnit v).val, (adjoinedUnit v)⁻¹.val})

/-- The algebra maps that realise it by functions of the logarithms over `D_n ⊗ D_n`: the adjoined
element becomes such a function, with the value `1` where all logarithms vanish. -/
abbrev LogRealisation (k : Type*) [Field k] (v : kˣ) (n : ℕ) : Type _ :=
  {ψ : extendedTorus v n →ₐ[k] LogTorus k v n //
    (∀ x h, ψ ⟨ofCompletion v (toCompletion v x), h⟩ = LogExtension.of _ _ _ x) ∧
      ∀ h, ∃ f, f 0 = 1 ∧ ψ ⟨(adjoinedUnit v).val, h⟩ = LogExtension.ofFun _ _ _ f}

/-- The invertible elements of the extension that are the function `q ^ (∑ c i j H i ⊗ H' j)` of the
logarithms in such a realisation. -/
abbrev CartanUnit (k : Type*) [Field k] (v : kˣ) (n : ℕ) : Type _ :=
  {u : (CartanExtension k v n)ˣ // ∃ (ψ : LogRealisation k v n) (h : u.val ∈ extendedTorus v n),
    ψ.1 ⟨u.val, h⟩ = cartanExponential v n}

/-- For `q` no root of unity the adjoined element is this function in every such realisation. -/
theorem LogRealisation.apply_adjoinedUnit (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (ψ : LogRealisation k v n) (h) : ψ.1 ⟨(adjoinedUnit v).val, h⟩ = cartanExponential v n := by
  refine (apply_eq_cartanFunction firstFactor_imageK secondFactor_imageK' hv
    (adjoinedUnit_mul_ofCompletion v) ψ.2 h).trans (congrArg _ (funext fun h => ?_))
  rw [cartanFunction, ← Int.floor_intCast (R := ℚ) (_ ⬝ᵥ _), ← sum_inverseCartan]
  rfl

/-- For `n ≠ 0` and `q` no root of unity no other element is this function in such a realisation,
and there is one. -/
theorem nonempty_unique_cartanUnit (hn : n ≠ 0) (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    Nonempty (Unique (CartanUnit k v n)) := by
  have := NeZero.mk hn
  obtain ⟨A, _, _, f, _, hf, hu⟩ := exists_cartanFactor_extension v n
  obtain ⟨φ, rfl, -⟩ := exists_algHom_cartanExtension v f hu
  have hx : Function.Injective (toCompletion (n := n) v) := by
    rw [toCompletion_eq_torusToHahn]
    exact QuasiRFactorisation.torusToHahn_injective
  obtain ⟨ψ, hψ, h⟩ := existsUnique_realisation firstFactor_imageK secondFactor_imageK' hv
    (g := (ofCompletion v).comp (toCompletion v))
    ((Function.Injective.of_comp (f := φ) (g := ofCompletion v) hf).comp hx)
    (adjoinedUnit_mul_ofCompletion v)
  have hc := LogRealisation.apply_adjoinedUnit v hv ⟨ψ, (h ψ).2 rfl⟩
    (Algebra.subset_adjoin (.inr (.inl rfl)))
  refine ⟨⟨⟨_, _, _, hc⟩⟩, fun ⟨u, φ, hu, hφ⟩ => Subtype.ext (Units.ext ?_)⟩
  rw [(h _).1 φ.2, ← hc] at hφ
  exact congrArg Subtype.val (hψ hφ)

open scoped Classical in
/-- The Cartan factor `𝒦 = q ^ (∑ c i j H i ⊗ H' j)` of the universal R-matrix: the one invertible
element of the extension of the completion that is this function of the logarithms `H i` of the
`K i ⊗ 1 = q ^ H i` and `H' j` of the `1 ⊗ K' j = q ^ H' j`, where `(c i j)` is the inverse of the
Cartan matrix. On `D_n ⊗ D_n` it conjugates by `Ad_𝒦`, for every `n` and `q`, by
`FurtherTheory.ClusterRealisation.cartanFactor_mul_ofCompletion`.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: The second factor has `H'`, not `H`: `𝒦` has to conjugate `E i ⊗ 1` to `E i ⊗ K' i`. As `𝒦` is no series, the extension adjoins a unit for it, read here as a function of the logarithms with the value `1` where they vanish; for `n = 0` or `q` a root of unity `𝒦` is that unit. On `D_n ⊗ D_n` the conjugation is the `Ad_𝒦` of p.21 (`adCartan`), with the values of p.23. -/
noncomputable def cartanFactor : (CartanExtension k v n)ˣ :=
  if h : n ≠ 0 ∧ ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1 then
    let _ : Unique (CartanUnit k v n) := (nonempty_unique_cartanUnit v h.1 h.2).some
    (default : CartanUnit k v n).1
  else adjoinedUnit v

/-- The universal R-matrix `R = R̄ 𝒦` of `U_q(sl_(n+1))` in the extension by the Cartan factor
of that of the tensor square: the quasi R-matrix times the Cartan factor, with the first tensor
factor at the left puncture, as in `tensorEmbedding`. It carries every coproduct to the opposite
one, `R Δ(x) = Δᵒᵖ(x) R` for `x` in `D_q(𝔟)`, by
`FurtherTheory.ClusterRealisation.universalRImage_mul_comulImage`.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: as for `quasiRMatrix` the tensor square is that of `D_q(𝔟)` inside `D_n ⊗ D_n`, whose completion is extended by the element `cartanFactor`; the quasi R-matrix stands left of the Cartan factor, as on p.21. -/
noncomputable def universalRImage : CartanExtension k v n :=
  ofCompletion v (quasiRMatrix (n := n) v) * (cartanFactor (n := n) v).val

end QuantumGroup.ClusterRealisation
