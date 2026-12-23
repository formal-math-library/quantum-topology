/-
The adjunction between the tensor functor and the hom functor of a p-DG bimodule.
-/
import Canon.Published3.PDG.BimoduleHom
import Canon.Published3.PDG.BimoduleTensor

/-!
# The tensor-hom adjunction for p-DG modules

For a p-DG `(A, B)`-bimodule `X` the functor `X ⊗_B -` is left adjoint to `HOM_A(X, -)`.

## Main definitions

* `Published3.PDG.Bimodule.adjunction X`: the adjunction.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published3.PDG.Bimodule

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}
  (X : Bimodule A B) {N : PDG.Mod B} {M : PDG.Mod A}

/-- The class of `x ⊗ n` in `X ⊗_B N`. -/
def tmul (x : X.carrier) (n : N.carrier) : (X.tensor N).carrier :=
  (X.relations N).mkQ (x ⊗ₜ[k] n)

variable {X}

/-- The action of `A` on the class of a pure tensor. -/
theorem smul_tmul (a : A.carrier) (x : X.carrier) (n : N.carrier) :
    a • X.tmul x n = X.tmul (a • x) n :=
  rfl

/-- Elements of `B` move across the tensor sign. -/
theorem tmul_smul (x : X.carrier) (b : B.carrier) (n : N.carrier) :
    X.tmul x (b • n) = X.tmul (op b • x) n :=
  ((Submodule.Quotient.eq _).2 (relation_mem x b n)).symm

/-- The degrees of the classes of pure tensors. -/
theorem tmul_mem {x : X.carrier} {n : N.carrier} {i j : ℤ} (hx : x ∈ X.grading i)
    (hn : n ∈ N.grading j) : X.tmul x n ∈ (X.tensor N).grading (i + j) :=
  ⟨_, Submodule.tmul_mem_tensorGrading (k := k) hx hn, rfl⟩

/-- The differential of the class of a pure tensor. -/
theorem d_tmul (x : X.carrier) (n : N.carrier) :
    (X.tensor N).d (X.tmul x n) = X.tmul (X.d x) n + X.tmul x (N.d n) :=
  rfl

/-- The map `x ↦ f (x ⊗ n)`. -/
def curryAt (f : X.tensor N ⟶ M) (n : N.carrier) : X.carrier →ₗ[A.carrier] M.carrier where
  toFun x := f.toLinearMap (X.tmul x n)
  map_add' x y := by
    rw [tmul, add_tmul, map_add]
    exact map_add f.toLinearMap _ _
  map_smul' a x := by
    rw [← smul_tmul, map_smul, RingHom.id_apply]

/-- The map `x ↦ f (x ⊗ n)` is additive in `n`. -/
theorem curryAt_add (f : X.tensor N ⟶ M) (m n : N.carrier) :
    curryAt f (m + n) = curryAt f m + curryAt f n := LinearMap.ext fun x => by
  show f.toLinearMap (X.tmul x (m + n)) = f.toLinearMap (X.tmul x m) + f.toLinearMap (X.tmul x n)
  rw [tmul, tmul_add, map_add]
  exact map_add f.toLinearMap _ _

/-- The degree of the map `x ↦ f (x ⊗ n)` is that of `n`. -/
theorem curryAt_mem (f : X.tensor N ⟶ M) {j : ℤ} {n : N.carrier} (hn : n ∈ N.grading j) :
    curryAt f n ∈ mapsOfDegree X.toMod M j := fun _ _ hx => f.map_mem _ _ (tmul_mem hx hn)

/-- The map `x ↦ f (x ⊗ n)` is a finite sum of homogeneous maps. -/
theorem curryAt_mem_gradedHom (f : X.tensor N ⟶ M) (n : N.carrier) :
    curryAt f n ∈ gradedHom X.toMod M := by
  induction n using N.isInternal.induction_on with
  | zero =>
    have h : curryAt f 0 = 0 := by simpa using curryAt_add f 0 0
    exact h ▸ zero_mem _
  | add m n hm hn => exact curryAt_add f m n ▸ add_mem hm hn
  | mem j n hn => exact Submodule.mem_iSup_of_mem j (curryAt_mem f hn)

/-- The morphism `n ↦ (x ↦ f (x ⊗ n))`. -/
def curry (f : X.tensor N ⟶ M) : N ⟶ X.hom M where
  toLinearMap :=
    { toFun := fun n => ⟨curryAt f n, curryAt_mem_gradedHom f n⟩
      map_add' := fun m n => Subtype.ext (curryAt_add f m n)
      map_smul' := fun b n => Subtype.ext <| LinearMap.ext fun x =>
        congrArg f.toLinearMap (tmul_smul x b n) }
  map_mem _ _ hn := curryAt_mem f hn
  map_d n := Subtype.ext <| LinearMap.ext fun x => by
    show f.toLinearMap (X.tmul x (N.d n)) =
      M.d (f.toLinearMap (X.tmul x n)) - f.toLinearMap (X.tmul (X.d x) n)
    rw [← f.map_d, d_tmul, map_add, add_sub_cancel_left]

/-- The map `x ⊗ n ↦ (g n)(x)` before the relations. -/
def uncurryTensor (g : N ⟶ X.hom M) : X.carrier ⊗[k] N.carrier →ₗ[A.carrier] M.carrier :=
  AlgebraTensorModule.lift
    { toFun := fun x =>
        { toFun := fun n => (g.toLinearMap n).1 x
          map_add' := fun m n => by
            rw [map_add]
            rfl
          map_smul' := fun c n => by
            rw [LinearMap.map_smul_of_tower]
            rfl }
      map_add' := fun x y => LinearMap.ext fun n => map_add (g.toLinearMap n).1 x y
      map_smul' := fun a x => LinearMap.ext fun n => map_smul (g.toLinearMap n).1 a x }

/-- The morphism `x ⊗ n ↦ (g n)(x)`. -/
def uncurry (g : N ⟶ X.hom M) : X.tensor N ⟶ M where
  toLinearMap := (X.relations N).liftQ (uncurryTensor g) <| Submodule.span_le.2 <| by
    rintro _ ⟨x, b, n, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact congrArg (fun f : (X.hom M).carrier => f.1 x) (g.toLinearMap.map_smul b n).symm
  map_mem i m hm := by
    obtain ⟨t, ht, rfl⟩ := hm
    show uncurryTensor g t ∈ M.grading i
    refine Submodule.tensorGrading_induction (p := fun t => uncurryTensor g t ∈ M.grading i)
      (by rw [map_zero]; exact zero_mem _) (fun r s hrs x hx n hn => ?_)
      (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
      (fun c t ht => by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ht) ht
    exact hrs ▸ g.map_mem s n hn r x hx
  map_d m := by
    obtain ⟨t, rfl⟩ := (X.relations N).mkQ_surjective m
    let D : Module.End k (X.carrier ⊗[k] N.carrier) :=
      TensorProduct.map X.d LinearMap.id + TensorProduct.map LinearMap.id N.d
    show uncurryTensor g (D t) = M.d (uncurryTensor g t)
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul x n =>
      have h : (g.toLinearMap (N.d n)).1 x =
          M.d ((g.toLinearMap n).1 x) - (g.toLinearMap n).1 (X.d x) :=
        congrArg (fun f : (X.hom M).carrier => f.1 x) (g.map_d n)
      show uncurryTensor g (X.d x ⊗ₜ[k] n + x ⊗ₜ[k] N.d n) = M.d ((g.toLinearMap n).1 x)
      rw [map_add]
      exact (congrArg ((g.toLinearMap n).1 (X.d x) + ·) h).trans (add_sub_cancel _ _)
    | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

/-- The morphisms out of `X ⊗_B N` are the morphisms into `HOM_A(X, M)`. -/
def homEquiv (N : PDG.Mod B) (M : PDG.Mod A) : (X.tensor N ⟶ M) ≃ (N ⟶ X.hom M) where
  toFun := curry
  invFun := uncurry
  left_inv f := PDG.Mod.Hom.ext <| LinearMap.ext fun m => by
    obtain ⟨t, rfl⟩ := (X.relations N).mkQ_surjective m
    show uncurryTensor (curry f) t = f.toLinearMap ((X.relations N).mkQ t)
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact (map_zero f.toLinearMap).symm
    | tmul x n => rfl
    | add s t hs ht => rw [map_add, map_add, hs, ht]; exact (map_add f.toLinearMap _ _).symm
  right_inv g := rfl

variable (X)

/-- The **tensor-hom adjunction** of a p-DG `(A, B)`-bimodule `X`: the morphisms `f : X ⊗_B N → M`
of p-DG modules over `A` correspond to the morphisms `g : N → HOM_A(X, M)` over `B`, naturally in
`N` and `M`, by `(g n)(x) = f (x ⊗ n)`.

See more: qi-hopfological-algebra p.38
Convention: the source's module algebras over a Hopf algebra are here p-DG algebras, which are those over the Hopf algebra of `p`-complexes; the isomorphism is stated for morphisms, which are the elements of degree zero and differential zero of its two sides. -/
def adjunction : X.tensorFunctor ⊣ X.homFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun {N' _ _} _ _ => PDG.Mod.hom_ext fun m => by
        obtain ⟨t, rfl⟩ := (X.relations N').mkQ_surjective m
        induction t using TensorProduct.induction_on with
        | zero =>
          rw [map_zero]
          exact (map_zero _).trans (map_zero _).symm
        | tmul x n => rfl
        | add s t hs ht =>
          rw [map_add]
          exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hs ht).trans (map_add _ _ _).symm)
      homEquiv_naturality_right := fun _ _ => rfl }

end Published3.PDG.Bimodule
