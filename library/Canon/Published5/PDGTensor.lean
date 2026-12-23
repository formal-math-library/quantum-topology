/-
Tensor products of p-DG bimodules with p-DG modules.
-/
import Canon.Algebra.PDG.Tensor
import Canon.Lemmas.PDG.Derived.ModCategory
import Canon.Lemmas.PDG.TensorHomotopy
import Canon.Morita.RelativeTensor
import Canon.Published5.PDGOpposite

/-!
# Tensor functors of p-DG bimodules

A p-DG bimodule `X` over two p-DG algebras `A` and `B` is a p-DG module over `A ⊗ Bᵒᵖ`.  The tensor
product `X ⊗_B N` with a p-DG module `N` over `B` is a p-DG module over `A` with the differential
`∂ (x ⊗ n) = ∂ x ⊗ n + x ⊗ ∂ n`.  This functor respects homotopies.

## Main definitions

* `Published5.PDG.Bimodule A B`: p-DG bimodules.
* `Published5.PDG.ofRightAction`: a left module with a right action as a bimodule.
* `Published5.PDG.tensorFunctor`: the functors `X ⊗_B -`, natural in the bimodule `X`.
* `Published5.PDG.homotopyTensor X`: the functor `X ⊗_B -` on homotopy categories.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

/-- The differential kills the unit. -/
theorem d_one (A : Alg k p δ) : A.d 1 = 0 := by
  simpa using A.isPDGAlgebra.leibniz 1 1

variable [Fact p.Prime] [CharP k p]

/-- A p-DG bimodule over `A` and `B`, with `A` acting on the left and `B` on the right: a p-DG
module over `A ⊗ Bᵒᵖ`. -/
abbrev Bimodule (A B : Alg k p δ) :=
  Mod (Alg.tensor A (opposite B))

section Actions

variable (A B : Alg k p δ)

/-- The inclusion `a ↦ a ⊗ 1` of `A` into `A ⊗ B`. -/
def inl : A.carrier →ₐ[k] (Alg.tensor A B).carrier :=
  (Algebra.TensorProduct.includeLeft : A.carrier →ₐ[k] A.carrier ⊗[k] B.carrier)

/-- The inclusion `b ↦ 1 ⊗ b` of `B` into `A ⊗ B`. -/
def inr : B.carrier →ₐ[k] (Alg.tensor A B).carrier :=
  (Algebra.TensorProduct.includeRight : B.carrier →ₐ[k] A.carrier ⊗[k] B.carrier)

variable {A B}

/-- The images of the two inclusions commute. -/
theorem inl_mul_inr (a : A.carrier) (b : B.carrier) :
    inl A B a * inr A B b = inr A B b * inl A B a := by
  change (a ⊗ₜ[k] (1 : B.carrier)) * ((1 : A.carrier) ⊗ₜ[k] b) =
    ((1 : A.carrier) ⊗ₜ[k] b) * (a ⊗ₜ[k] (1 : B.carrier))
  simp

/-- The first inclusion commutes with the differentials. -/
theorem d_inl (a : A.carrier) : (Alg.tensor A B).d (inl A B a) = inl A B (A.d a) := by
  change A.d a ⊗ₜ[k] (1 : B.carrier) + a ⊗ₜ[k] B.d 1 = A.d a ⊗ₜ[k] (1 : B.carrier)
  rw [d_one, tmul_zero, add_zero]

/-- The second inclusion commutes with the differentials. -/
theorem d_inr (b : B.carrier) : (Alg.tensor A B).d (inr A B b) = inr A B (B.d b) := by
  change A.d 1 ⊗ₜ[k] b + (1 : A.carrier) ⊗ₜ[k] B.d b = (1 : A.carrier) ⊗ₜ[k] B.d b
  rw [d_one, zero_tmul, zero_add]

/-- The first inclusion has degree zero. -/
theorem inl_mem {i : ℤ} {a : A.carrier} (ha : a ∈ A.grading i) :
    inl A B a ∈ (Alg.tensor A B).grading i := by
  have := Submodule.tmul_mem_tensorGrading (Q := B.grading) ha B.isPDGAlgebra.graded.one_mem
  rwa [add_zero] at this

/-- The second inclusion has degree zero. -/
theorem inr_mem {i : ℤ} {b : B.carrier} (hb : b ∈ B.grading i) :
    inr A B b ∈ (Alg.tensor A B).grading i := by
  have := Submodule.tmul_mem_tensorGrading (P := A.grading) A.isPDGAlgebra.graded.one_mem hb
  rwa [zero_add] at this

end Actions

variable {A B : Alg k p δ}

/-- The bimodule of a left module `V` with a right action `ρ`, a left action of the opposite algebra
that commutes with the left one, adds degrees and obeys the Leibniz rule. -/
def ofRightAction (V : Mod A) (ρ : (opposite B).carrier →ₐ[k] Module.End k V.carrier)
    (hcomm : ∀ (a : A.carrier) b v, a • ρ b v = ρ b (a • v))
    (hdeg : ∀ i j, ∀ b ∈ (opposite B).grading i, ∀ v ∈ V.grading j, ρ b v ∈ V.grading (i + j))
    (hd : ∀ b v, V.d (ρ b v) = ρ ((opposite B).d b) v + ρ b (V.d v)) : Bimodule A B :=
  let σ : A.carrier ⊗[k] (opposite B).carrier →ₐ[k] Module.End k V.carrier :=
    Algebra.TensorProduct.lift (Algebra.lsmul k k V.carrier) ρ fun a b => LinearMap.ext (hcomm a b)
  letI : _root_.Module (Alg.tensor A (opposite B)).carrier V.carrier :=
    _root_.Module.compHom _ σ.toRingHom
  haveI : IsScalarTower k (Alg.tensor A (opposite B)).carrier V.carrier :=
    ⟨fun r z v => LinearMap.congr_fun (map_smul σ r z) v⟩
  { carrier := V.carrier
    grading := V.grading
    d := V.d
    isInternal := V.isInternal
    smul_mem := fun i j z v hz hv => by
      change σ z v ∈ _
      refine Submodule.tensorGrading_induction (p := fun z => σ z v ∈ V.grading (i + j))
        (by simp) (fun s t hst a ha b hb => ?_)
        (fun z w hz hw => by rw [map_add]; exact add_mem hz hw)
        (fun r z hz => by rw [map_smul]; exact Submodule.smul_mem _ r hz) hz
      rw [← hst, add_assoc]
      exact V.smul_mem ha (hdeg t j b hb v hv)
    map_mem := V.map_mem
    leibniz := fun (z : A.carrier ⊗[k] (opposite B).carrier) v => by
      change V.d (σ z v) = σ ((TensorProduct.map A.d LinearMap.id +
        TensorProduct.map LinearMap.id (opposite B).d :
          Module.End k (A.carrier ⊗[k] (opposite B).carrier)) z) v + σ z (V.d v)
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have h : ∀ a b v, σ (a ⊗ₜ[k] b) v = a • ρ b v := fun _ _ _ => rfl
        simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add, h,
          V.leibniz, hd, smul_add, add_assoc]
      | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]; abel
    pow_eq_zero := V.pow_eq_zero }

/-- The commuting actions of `A` from the left and of `B` from the right on a bimodule. -/
def actions (X : Bimodule A B) : Morita.Bimodule k A.carrier B.carrier X.carrier where
  lsmul := (Algebra.lsmul k k X.carrier).comp (inl A (opposite B))
  rsmul := (Algebra.lsmul k k X.carrier).comp (inr A (opposite B))
  lsmul_rsmul a b x := (smul_smul _ _ x).trans
    ((congrArg (· • x) (inl_mul_inr (B := opposite B) a b)).trans (smul_smul _ _ x).symm)

omit [Fact p.Prime] [CharP k p] in
/-- A left module, with the ground ring acting from the right. -/
def leftAction (N : Mod B) : Morita.Bimodule k B.carrier k N.carrier where
  lsmul := Algebra.lsmul k k N.carrier
  rsmul := (Algebra.ofId k (Module.End k N.carrier)).comp (AlgEquiv.toOpposite k k).symm.toAlgHom
  lsmul_rsmul b c n := smul_comm b c.unop n

section Tensor

open Morita.Bimodule (Tensor balancing)

variable (X : Bimodule A B) (N : Mod B)

/-- The projection of `X ⊗ N` onto `X ⊗_B N`. -/
def proj : X.carrier ⊗[k] N.carrier →ₗ[k] Tensor (actions X) (leftAction N) :=
  (balancing (actions X) (leftAction N)).mkQ

/-- Every vector of `X ⊗_B N` comes from `X ⊗ N`. -/
theorem proj_surjective : Function.Surjective (proj X N) :=
  (balancing (actions X) (leftAction N)).mkQ_surjective

/-- The relations `(x · b) ⊗ n = x ⊗ (b · n)` are homogeneous, so `X ⊗_B N` is the direct sum of the
images of the pieces of `X ⊗ N`. -/
theorem isInternal_map_proj : DirectSum.IsInternal fun i =>
    (Submodule.tensorGrading X.grading N.grading i).map (proj X N) := by
  refine Soergel.Internal.isInternal_map_of_span _
    (PComplex.isInternal_tensorGrading _ X.isInternal N.isInternal) _ (proj_surjective X N)
    {z | ∃ i, ∃ x ∈ X.grading i, ∃ j, ∃ b ∈ B.grading j, ∃ l, ∃ n ∈ N.grading l,
      ((actions X).rsmul (op b) x) ⊗ₜ[k] n - x ⊗ₜ[k] (b • n) = z} ?_ ?_
  · refine (Submodule.ker_mkQ _).trans (le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_mono ?_))
    · rintro _ ⟨⟨x, b, n⟩, rfl⟩
      change ((actions X).rsmul (op b) x) ⊗ₜ[k] n - x ⊗ₜ[k] (b • n) ∈ _
      induction x using Soergel.Internal.induction_of_isInternal _ X.isInternal with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, add_tmul, add_tmul, add_sub_add_comm]
        exact add_mem hx hy
      | mem i x hx =>
        induction b using Soergel.Internal.induction_of_isInternal _ B.isPDGAlgebra.isInternal with
        | zero => simp
        | add a b ha hb =>
          rw [op_add, map_add, LinearMap.add_apply, add_tmul, add_smul, tmul_add, add_sub_add_comm]
          exact add_mem ha hb
        | mem j b hb =>
          induction n using Soergel.Internal.induction_of_isInternal _ N.isInternal with
          | zero => simp
          | add m n hm hn =>
            rw [tmul_add, smul_add, tmul_add, add_sub_add_comm]
            exact add_mem hm hn
          | mem l n hn => exact Submodule.subset_span ⟨i, x, hx, j, b, hb, l, n, hn, rfl⟩
    · rintro _ ⟨i, x, -, j, b, -, l, n, -, rfl⟩
      exact ⟨(x, b, n), rfl⟩
  · rintro _ ⟨i, x, hx, j, b, hb, l, n, hn, rfl⟩
    refine ⟨i + (j + l), sub_mem ?_ (Submodule.tmul_mem_tensorGrading hx (N.smul_mem hb hn))⟩
    rw [← add_assoc, add_comm i j]
    exact Submodule.tmul_mem_tensorGrading
      (X.smul_mem (inr_mem (show op b ∈ (opposite B).grading j from ⟨b, hb, rfl⟩)) hx) hn

/-- The differential `∂ ⊗ 1 + 1 ⊗ ∂` of `X ⊗ N`. -/
abbrev totalD : Module.End k (X.carrier ⊗[k] N.carrier) :=
  TensorProduct.map X.d LinearMap.id + TensorProduct.map LinearMap.id N.d

/-- The differential `∂ ⊗ 1 + 1 ⊗ ∂` of `X ⊗_B N`. -/
def tensorD : Module.End k (Tensor (actions X) (leftAction N)) :=
  Tensor.lift ((Morita.Bimodule.tmul (actions X) (leftAction N)).compl₁₂ X.d LinearMap.id +
    (Morita.Bimodule.tmul (actions X) (leftAction N)).compl₁₂ LinearMap.id N.d) fun b x n => by
      have h : X.d ((actions X).rsmul (op b) x) =
          (actions X).rsmul (op (B.d b)) x + (actions X).rsmul (op b) (X.d x) :=
        (X.leibniz _ x).trans (congrArg (· • x + _) (d_inr (B := opposite B) (op b)))
      have h' : N.d ((leftAction N).lsmul b n) =
          (leftAction N).lsmul (B.d b) n + (leftAction N).lsmul b (N.d n) := N.leibniz b n
      simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply, h, h', map_add,
        Morita.Bimodule.tmul_rsmul]
      abel

/-- The projection commutes with the differentials. -/
theorem tensorD_proj (z : X.carrier ⊗[k] N.carrier) :
    tensorD X N (proj X N z) = proj X N (totalD X N z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x n => exact (map_add (proj X N) (X.d x ⊗ₜ[k] n) (x ⊗ₜ[k] N.d n)).symm
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The projection commutes with the iterated differentials. -/
theorem tensorD_pow_proj (i : ℕ) (z : X.carrier ⊗[k] N.carrier) :
    (tensorD X N ^ i) (proj X N z) = proj X N ((totalD X N ^ i) z) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, tensorD_proj,
      Module.End.mul_apply]

/-- The tensor product `X ⊗_B N` of a bimodule over `A` and `B` with a module over `B`: the module
over `A` with the total grading and the differential `∂ (x ⊗ n) = ∂ x ⊗ n + x ⊗ ∂ n`. -/
def tensor : Mod A :=
  letI : _root_.Module A.carrier (Tensor (actions X) (leftAction N)) :=
    _root_.Module.compHom _ ((actions X).tensor (leftAction N)).lsmul.toRingHom
  haveI : IsScalarTower k A.carrier (Tensor (actions X) (leftAction N)) :=
    ⟨fun r a z => LinearMap.congr_fun (map_smul ((actions X).tensor (leftAction N)).lsmul r a) z⟩
  { carrier := Tensor (actions X) (leftAction N)
    grading := fun i => (Submodule.tensorGrading X.grading N.grading i).map (proj X N)
    d := tensorD X N
    isInternal := isInternal_map_proj X N
    smul_mem := by
      rintro i j a _ ha ⟨z, hz, rfl⟩
      have h : Submodule.tensorGrading X.grading N.grading j ≤
          ((Submodule.tensorGrading X.grading N.grading (i + j)).map (proj X N)).comap
            (((actions X).tensor (leftAction N)).lsmul a ∘ₗ proj X N) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨s, t, rfl, x, hx, n, hn, rfl⟩
        rw [← add_assoc]
        exact ⟨_, Submodule.tmul_mem_tensorGrading (X.smul_mem (inl_mem ha) hx) hn, rfl⟩
      exact h hz
    map_mem := by
      rintro i _ ⟨z, hz, rfl⟩
      exact ⟨_, PComplex.tensorDifferential_mem X.grading X.map_mem N.map_mem hz,
        (tensorD_proj X N z).symm⟩
    leibniz := fun a => LinearMap.congr_fun (Tensor.ext
      (f := tensorD X N ∘ₗ ((actions X).tensor (leftAction N)).lsmul a)
      (g := ((actions X).tensor (leftAction N)).lsmul (A.d a) +
        ((actions X).tensor (leftAction N)).lsmul a ∘ₗ tensorD X N)
      (LinearMap.ext₂ fun x n => by
        have h : X.d ((actions X).lsmul a x) =
            (actions X).lsmul (A.d a) x + (actions X).lsmul a (X.d x) :=
          (X.leibniz _ x).trans (congrArg (· • x + _) (d_inl (B := opposite B) a))
        simp [tensorD, h, add_assoc]))
    pow_eq_zero := LinearMap.ext fun z => by
      obtain ⟨z, rfl⟩ := proj_surjective X N z
      rw [tensorD_pow_proj, PComplex.tensorDerivation_pow Fact.out (CharP.cast_eq_zero k p)
        X.pow_eq_zero N.pow_eq_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] }

/-- The vector `x ⊗ n` of `X ⊗_B N`. -/
def tmul : X.carrier →ₗ[k] N.carrier →ₗ[k] (tensor X N).carrier :=
  Morita.Bimodule.tmul (actions X) (leftAction N)

variable {X N}

/-- The relation `(x · b) ⊗ n = x ⊗ (b · n)`. -/
theorem tmul_smul (b : B.carrier) (x : X.carrier) (n : N.carrier) :
    tmul X N x (b • n) = tmul X N (inr A (opposite B) (op b) • x) n :=
  (Morita.Bimodule.tmul_rsmul b x n).symm

/-- The algebra `A` acts on the left factor. -/
theorem smul_tmul (a : A.carrier) (x : X.carrier) (n : N.carrier) :
    a • tmul X N x n = tmul X N (inl A (opposite B) a • x) n :=
  rfl

/-- The differential of `x ⊗ n`. -/
theorem d_tmul (x : X.carrier) (n : N.carrier) :
    (tensor X N).d (tmul X N x n) = tmul X N (X.d x) n + tmul X N x (N.d n) :=
  rfl

/-- Degrees add. -/
theorem tmul_mem {i j : ℤ} {x : X.carrier} {n : N.carrier} (hx : x ∈ X.grading i)
    (hn : n ∈ N.grading j) : tmul X N x n ∈ (tensor X N).grading (i + j) :=
  ⟨x ⊗ₜ[k] n, Submodule.tmul_mem_tensorGrading hx hn, rfl⟩

variable {V : Type*} [AddCommGroup V] [_root_.Module k V]

/-- Linear maps out of `X ⊗_B N` that agree on the vectors `x ⊗ n` agree. -/
theorem tensor_ext {f g : (tensor X N).carrier →ₗ[k] V}
    (h : ∀ x n, f (tmul X N x n) = g (tmul X N x n)) : f = g :=
  Tensor.ext (LinearMap.ext₂ h)

/-- A linear map that takes the vectors `x ⊗ n` of degree `i` into a submodule takes all vectors of
degree `i` into it. -/
theorem tensor_map_mem {i : ℤ} {S : Submodule k V} (f : (tensor X N).carrier →ₗ[k] V)
    (h : ∀ a b, a + b = i → ∀ x ∈ X.grading a, ∀ n ∈ N.grading b, f (tmul X N x n) ∈ S)
    {z : (tensor X N).carrier} (hz : z ∈ (tensor X N).grading i) : f z ∈ S := by
  obtain ⟨z, hz, rfl⟩ := hz
  have h' : Submodule.tensorGrading X.grading N.grading i ≤ S.comap (f ∘ₗ proj X N) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, hab, x, hx, n, hn, rfl⟩
    exact h a b hab x hx n hn
  exact h' hz

/-- The linear map out of `X ⊗_B N` that a balanced bilinear map gives. -/
def tensorLift (f : X.carrier →ₗ[k] N.carrier →ₗ[k] V)
    (hf : ∀ b x n, f (inr A (opposite B) (op b) • x) n = f x (b • n)) :
    (tensor X N).carrier →ₗ[k] V :=
  Tensor.lift (s := actions X) (t := leftAction N) f hf

/-- The value on `x ⊗ n`. -/
@[simp]
theorem tensorLift_tmul (f : X.carrier →ₗ[k] N.carrier →ₗ[k] V) (hf) (x : X.carrier)
    (n : N.carrier) : tensorLift f hf (tmul X N x n) = f x n :=
  rfl

variable {X' X'' : Bimodule A B} {N' N'' : Mod B}

/-- The map `f ⊗ g` of the tensor products over `B`. -/
def tensorMap (f : X.carrier →ₗ[(Alg.tensor A (opposite B)).carrier] X'.carrier)
    (g : N.carrier →ₗ[B.carrier] N'.carrier) :
    (tensor X N).carrier →ₗ[A.carrier] (tensor X' N').carrier :=
  let φ := tensorLift ((tmul X' N').compl₁₂ (f.restrictScalars k) (g.restrictScalars k))
    fun b x n => by
      simp only [LinearMap.compl₁₂_apply, LinearMap.restrictScalars_apply, map_smul, tmul_smul]
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := fun a => LinearMap.congr_fun (tensor_ext
      (f := φ ∘ₗ Algebra.lsmul k k (tensor X N).carrier a)
      (g := Algebra.lsmul k k (tensor X' N').carrier a ∘ₗ φ)
      fun x n => congrArg (tmul X' N' · (g n)) (f.map_smul (inl A (opposite B) a) x)) }

/-- The value on `x ⊗ n`. -/
@[simp]
theorem tensorMap_tmul (f : X.carrier →ₗ[(Alg.tensor A (opposite B)).carrier] X'.carrier)
    (g : N.carrier →ₗ[B.carrier] N'.carrier) (x : X.carrier) (n : N.carrier) :
    tensorMap f g (tmul X N x n) = tmul X' N' (f x) (g n) :=
  rfl

/-- The morphism `μ ⊗ f` of the tensor products over `B`. -/
def tensorHom (μ : X ⟶ X') (f : N ⟶ N') : tensor X N ⟶ tensor X' N' where
  toLinearMap := tensorMap μ.toLinearMap f.toLinearMap
  map_mem i z hz := tensor_map_mem ((tensorMap μ.toLinearMap f.toLinearMap).restrictScalars k)
    (fun a b hab x hx n hn => hab ▸ tmul_mem (μ.map_mem a x hx) (f.map_mem b n hn)) hz
  map_d := LinearMap.congr_fun (tensor_ext
    (f := (tensorMap μ.toLinearMap f.toLinearMap).restrictScalars k ∘ₗ (tensor X N).d)
    (g := (tensor X' N').d ∘ₗ (tensorMap μ.toLinearMap f.toLinearMap).restrictScalars k)
    fun x n => by simp [d_tmul, μ.map_d, f.map_d])

/-- Morphisms out of `X ⊗_B N` that agree on the vectors `x ⊗ n` agree. -/
theorem tensor_hom_ext {M : Mod A} {f g : tensor X N ⟶ M}
    (h : ∀ x n, f.toLinearMap (tmul X N x n) = g.toLinearMap (tmul X N x n)) : f = g :=
  Mod.hom_ext fun z => LinearMap.congr_fun (tensor_ext (f := f.toLinearMap.restrictScalars k)
    (g := g.toLinearMap.restrictScalars k) h) z

/-- The morphism out of `X ⊗_B N` that a balanced pairing gives, if it is linear over `A`, of degree
zero and compatible with the differentials. -/
def tensorDesc {M : Mod A} (f : X.carrier →ₗ[k] N.carrier →ₗ[k] M.carrier)
    (hB : ∀ b x n, f (inr A (opposite B) (op b) • x) n = f x (b • n))
    (hA : ∀ a x n, f (inl A (opposite B) a • x) n = a • f x n)
    (hdeg : ∀ i j, ∀ x ∈ X.grading i, ∀ n ∈ N.grading j, f x n ∈ M.grading (i + j))
    (hd : ∀ x n, f (X.d x) n + f x (N.d n) = M.d (f x n)) : tensor X N ⟶ M where
  toLinearMap :=
    { toFun := tensorLift f hB
      map_add' := (tensorLift f hB).map_add
      map_smul' := fun a => LinearMap.congr_fun (tensor_ext
        (f := tensorLift f hB ∘ₗ Algebra.lsmul k k (tensor X N).carrier a)
        (g := Algebra.lsmul k k M.carrier a ∘ₗ tensorLift f hB) (hA a)) }
  map_mem _ _ hz := tensor_map_mem (tensorLift f hB)
    (fun a b hab x hx n hn => hab ▸ hdeg a b x hx n hn) hz
  map_d := LinearMap.congr_fun (tensor_ext (f := tensorLift f hB ∘ₗ (tensor X N).d)
    (g := M.d ∘ₗ tensorLift f hB) fun x n => (map_add (tensorLift f hB)
      (tmul X N (X.d x) n) (tmul X N x (N.d n))).trans (hd x n))

/-- The tensor functors `X ⊗_B -` from p-DG modules over `B` to p-DG modules over `A`, natural in
the bimodule `X`: the quotient of `X ⊗ N` by the relations `(x · b) ⊗ n = x ⊗ (b · n)`, with the
action of `A` on `X`, the total grading and the differential `∂ (x ⊗ n) = ∂ x ⊗ n + x ⊗ ∂ n`.

See more: khovanov-qi-approach-categorification-some p.21
See more: qi-hopfological-algebra p.38 -/
def tensorFunctor : Bimodule A B ⥤ Mod B ⥤ Mod A where
  obj X :=
    { obj := tensor X
      map := tensorHom (𝟙 X)
      map_id := fun _ => tensor_hom_ext fun _ _ => rfl
      map_comp := fun _ _ => tensor_hom_ext fun _ _ => rfl }
  map μ :=
    { app := fun N => tensorHom μ (𝟙 N)
      naturality := fun _ _ _ => tensor_hom_ext fun _ _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => tensor_hom_ext fun _ _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => tensor_hom_ext fun _ _ => rfl)

/-- The map `f ⊗ g` on classes of vectors of `X ⊗ N`. -/
theorem tensorMap_proj (f : X.carrier →ₗ[(Alg.tensor A (opposite B)).carrier] X'.carrier)
    (g : N.carrier →ₗ[B.carrier] N'.carrier) (z : X.carrier ⊗[k] N.carrier) :
    tensorMap f g (proj X N z) =
      proj X' N' (TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) z) :=
  LinearMap.congr_fun (TensorProduct.ext'
    (g := (tensorMap f g).restrictScalars k ∘ₗ proj X N)
    (h := proj X' N' ∘ₗ TensorProduct.map (f.restrictScalars k) (g.restrictScalars k))
    fun _ _ => rfl) z

/-- The tensor product with a null-homotopic map is null-homotopic. -/
theorem isNullHomotopic_tensorMap (X : Bimodule A B) {g : N.carrier →ₗ[B.carrier] N'.carrier}
    (hg : IsNullHomotopic B.carrier (M := N) (N := N') g) :
    IsNullHomotopic A.carrier (M := tensor X N) (N := tensor X N')
      (tensorMap (LinearMap.id : X.carrier →ₗ[_] X.carrier) g) := by
  obtain ⟨h, hdeg, hh⟩ := hg
  refine ⟨tensorMap LinearMap.id h, fun i z hz => ?_, fun z => ?_⟩
  · refine tensor_map_mem ((tensorMap LinearMap.id h).restrictScalars k)
      (fun a b hab x hx n hn => ?_) hz
    rw [← hab, add_sub_assoc]
    exact tmul_mem hx (hdeg b n hn)
  · obtain ⟨z, rfl⟩ := proj_surjective X N z
    have hS : g.restrictScalars k = ∑ i ∈ Finset.range p,
        (N'.d ^ (p - 1 - i)).comp ((h.restrictScalars k).comp (N.d ^ i)) := by
      refine LinearMap.ext fun n => (hh n).trans ?_
      rw [LinearMap.sum_apply, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
      rfl
    have key := congrArg (fun T => proj X N' (T z))
      ((congrArg (LinearMap.lTensor X.carrier) hS).trans (PComplex.sum_homotopy_tensor_left N.d N'.d
        X.d Fact.out (CharP.cast_eq_zero k p) (h.restrictScalars k)))
    refine (tensorMap_proj _ _ z).trans (key.trans ?_)
    rw [LinearMap.sum_apply, map_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
    exact ((congrArg (fun y => (tensorD X N' ^ i) (tensorMap LinearMap.id h y))
      (tensorD_pow_proj X N (p - 1 - i) z)).trans ((congrArg (tensorD X N' ^ i)
        (tensorMap_proj _ _ _)).trans (tensorD_pow_proj X N' i _))).symm

/-- The tensor functor takes homotopic morphisms to homotopic ones. -/
theorem homotopic_tensorFunctor (X : Bimodule A B) {f g : N ⟶ N'} (h : homotopic B f g) :
    homotopic A ((tensorFunctor.obj X).map f) ((tensorFunctor.obj X).map g) :=
  (isNullHomotopic_tensorMap X (g := f.toLinearMap - g.toLinearMap) h).congr <|
    LinearMap.congr_fun <| tensor_ext
      (f := (tensorMap (LinearMap.id : X.carrier →ₗ[_] X.carrier)
        (f.toLinearMap - g.toLinearMap)).restrictScalars k)
      (g := (tensorHom (𝟙 X) f - tensorHom (𝟙 X) g).toLinearMap.restrictScalars k)
      fun x n => map_sub (tmul X _ x) (f.toLinearMap n) (g.toLinearMap n)

end Tensor

/-- The tensor functor `X ⊗_B -` on homotopy categories: it takes homotopic morphisms to homotopic
ones.

See more: qi-hopfological-algebra p.39 -/
def homotopyTensor (X : Bimodule A B) : HomotopyCategory B ⥤ HomotopyCategory A :=
  CategoryTheory.Quotient.lift _ (tensorFunctor.obj X ⋙ toHomotopy A) fun _ _ _ _ h =>
    CategoryTheory.Quotient.sound _ (homotopic_tensorFunctor X h)

end Published5.PDG
