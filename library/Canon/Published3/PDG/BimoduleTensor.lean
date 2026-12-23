/-
The functor of tensoring with a p-DG bimodule.
-/
import Canon.Lemmas.Links3.PDG.HomogeneousMaps
import Canon.Lemmas.Links3.PDG.Quotient
import Canon.Published3.PDG.Bimodule
import Canon.Published3.PDG.TensorFunctor

/-!
# The tensor functor of a p-DG bimodule

For a p-DG `(A, B)`-bimodule `X` and a p-DG module `N` over `B` the tensor product `X ⊗_B N` is the
quotient of `X ⊗ N` by the relations `x b ⊗ n = x ⊗ b n`, a p-DG module over `A`.

## Main definitions

* `Published3.PDG.Bimodule.tensor X N`: the p-DG module `X ⊗_B N` over `A`.
* `Published3.PDG.Bimodule.tensorFunctor X`: the functor `X ⊗_B -`.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published3.PDG.Bimodule

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} (X : Bimodule A B)
  (N : PDG.Mod B)

/-- The relations `x b ⊗ n = x ⊗ b n` of the tensor product over `B`. -/
def relations : Submodule A.carrier (X.carrier ⊗[k] N.carrier) :=
  Submodule.span A.carrier {t | ∃ (x : X.carrier) (b : B.carrier) (n : N.carrier),
    t = (op b • x) ⊗ₜ[k] n - x ⊗ₜ[k] (b • n)}

variable {X N}

/-- The relations contain the differences `x b ⊗ n - x ⊗ b n`. -/
theorem relation_mem (x : X.carrier) (b : B.carrier) (n : N.carrier) :
    (op b • x) ⊗ₜ[k] n - x ⊗ₜ[k] (b • n) ∈ X.relations N :=
  Submodule.subset_span ⟨x, b, n, rfl⟩

/-- The differences `x b ⊗ n - x ⊗ b n` span the relations over the ground field. -/
theorem relations_le {S : Submodule k (X.carrier ⊗[k] N.carrier)}
    (hS : ∀ (x : X.carrier) (b : B.carrier) (n : N.carrier),
      (op b • x) ⊗ₜ[k] n - x ⊗ₜ[k] (b • n) ∈ S) :
    (X.relations N).restrictScalars k ≤ S := fun t (ht : t ∈ X.relations N) => by
  induction ht using Submodule.closure_induction with
  | zero => exact zero_mem _
  | add s t _ _ hs ht => exact add_mem hs ht
  | smul_mem a t ht =>
    obtain ⟨x, b, n, rfl⟩ := ht
    rw [smul_sub, smul_tmul', smul_tmul', smul_comm a (op b) x]
    exact hS _ _ _

variable [Fact p.Prime] [CharP k p]

/-- The relations are homogeneous. -/
theorem relations_le_iSup : (X.relations N).restrictScalars k ≤
    ⨆ i, (Published3.PDG.tensor X.toMod N).grading i ⊓ (X.relations N).restrictScalars k := by
  refine relations_le fun x b n => ?_
  induction x using X.isInternal.induction_on with
  | zero => rw [smul_zero, zero_tmul, zero_tmul, sub_zero]; exact zero_mem _
  | add x y hx hy => rw [smul_add, add_tmul, add_tmul, add_sub_add_comm]; exact add_mem hx hy
  | mem i x hx =>
    induction b using B.isPDGAlgebra.isInternal.induction_on with
    | zero => rw [op_zero, zero_smul, zero_smul, zero_tmul, tmul_zero, sub_zero]; exact zero_mem _
    | add b c hb hc =>
      rw [op_add, add_smul, add_smul, add_tmul, tmul_add, add_sub_add_comm]
      exact add_mem hb hc
    | mem j b hb =>
      induction n using N.isInternal.induction_on with
      | zero => rw [smul_zero, tmul_zero, tmul_zero, sub_zero]; exact zero_mem _
      | add m n hm hn => rw [smul_add, tmul_add, tmul_add, add_sub_add_comm]; exact add_mem hm hn
      | mem l n hn =>
        have h₁ := Submodule.tmul_mem_tensorGrading (k := k) (X.op_smul_mem hx hb) hn
        have h₂ := Submodule.tmul_mem_tensorGrading (k := k) hx (N.smul_mem hb hn)
        rw [← add_assoc] at h₂
        have h : (op b • x) ⊗ₜ[k] n - x ⊗ₜ[k] (b • n) ∈
          Submodule.tensorGrading (k := k) X.grading N.grading (i + j + l) := sub_mem h₁ h₂
        exact le_iSup (fun i => (Published3.PDG.tensor X.toMod N).grading i ⊓
          (X.relations N).restrictScalars k) (i + j + l) ⟨h, relation_mem x b n⟩

/-- The differential preserves the relations. -/
theorem d_mem_relations {t : (Published3.PDG.tensor X.toMod N).carrier} (ht : t ∈ X.relations N) :
    (Published3.PDG.tensor X.toMod N).d t ∈ X.relations N := by
  let D := (Published3.PDG.tensor X.toMod N).d
  have h : (X.relations N).restrictScalars k ≤ ((X.relations N).restrictScalars k).comap D :=
    relations_le fun x b n => by
      have h : D ((op b • x) ⊗ₜ[k] n - x ⊗ₜ[k] (b • n)) =
          ((op b • X.d x) ⊗ₜ[k] n - X.d x ⊗ₜ[k] (b • n)) +
            ((op (B.d b) • x) ⊗ₜ[k] n - x ⊗ₜ[k] (B.d b • n)) +
              ((op b • x) ⊗ₜ[k] N.d n - x ⊗ₜ[k] (b • N.d n)) := by
        refine (map_sub D _ _).trans ?_
        show (X.d (op b • x) ⊗ₜ[k] n + (op b • x) ⊗ₜ[k] N.d n) -
          (X.d x ⊗ₜ[k] (b • n) + x ⊗ₜ[k] N.d (b • n)) = _
        rw [X.leibniz_op, N.leibniz, add_tmul, tmul_add]
        abel
      show D _ ∈ X.relations N
      rw [h]
      exact add_mem (add_mem (relation_mem _ _ _) (relation_mem _ _ _)) (relation_mem _ _ _)
  exact h ht

variable (X N)

/-- The **tensor product `X ⊗_B N`** of a p-DG `(A, B)`-bimodule `X` and a p-DG module `N` over `B`:
the quotient of `X ⊗ N` by the relations `x b ⊗ n = x ⊗ b n`, with `A` acting on the left and the
differential `∂ (x ⊗ n) = ∂ x ⊗ n + x ⊗ ∂ n`.

See more: khovanov-qi-approach-categorification-some p.21 -/
def tensor : PDG.Mod A :=
  PDG.Mod.quotient (M := Published3.PDG.tensor X.toMod N) (S := X.relations N) relations_le_iSup
    fun _ => d_mem_relations

variable {N} {N' : PDG.Mod B}

/-- The map `x ⊗ n ↦ x ⊗ g n` for a map `g` of `B`-modules. -/
def tensorMap (g : N.carrier →ₗ[B.carrier] N'.carrier) :
    (X.tensor N).carrier →ₗ[A.carrier] (X.tensor N').carrier :=
  (X.relations N).mapQ (X.relations N')
    (AlgebraTensorModule.map LinearMap.id (g.restrictScalars k)) <| Submodule.span_le.2 <| by
      rintro _ ⟨x, b, n, rfl⟩
      refine Submodule.subset_span ⟨x, b, g n, ?_⟩
      rw [map_sub, AlgebraTensorModule.map_tmul, AlgebraTensorModule.map_tmul]
      exact congrArg (fun y => _ - x ⊗ₜ[k] y) (g.map_smul b n)

/-- The **tensor functor** of a p-DG `(A, B)`-bimodule `X`, from the p-DG modules over `B` to those
over `A`: it takes `N` to `X ⊗_B N` and a morphism `g` to `x ⊗ n ↦ x ⊗ g n`.

See more: khovanov-qi-approach-categorification-some p.21 -/
def tensorFunctor : PDG.Mod B ⥤ PDG.Mod A where
  obj N := X.tensor N
  map {N N'} g :=
    { toLinearMap := X.tensorMap g.toLinearMap
      map_mem := fun i m hm => by
        obtain ⟨t, ht, rfl⟩ := hm
        exact ⟨_, (tensorHom (𝟙 X.toMod) g).map_mem i t ht, rfl⟩
      map_d := fun m => by
        obtain ⟨t, rfl⟩ := (X.relations N).mkQ_surjective m
        exact congrArg (X.relations N').mkQ ((tensorHom (𝟙 X.toMod) g).map_d t) }
  map_id N := PDG.Mod.Hom.ext <| LinearMap.ext fun m => by
    obtain ⟨t, rfl⟩ := (X.relations N).mkQ_surjective m
    exact congrArg (X.relations N).mkQ
      (LinearMap.congr_fun (AlgebraTensorModule.map_id (R := k) (A := A.carrier)) t)
  map_comp {N N' N''} f g := PDG.Mod.Hom.ext <| LinearMap.ext fun m => by
    obtain ⟨t, rfl⟩ := (X.relations N).mkQ_surjective m
    exact congrArg (X.relations N'').mkQ (LinearMap.congr_fun (AlgebraTensorModule.map_comp (R := k)
      (A := A.carrier) LinearMap.id LinearMap.id (PDG.Mod.Hom.base g) (PDG.Mod.Hom.base f)) t)

end Published3.PDG.Bimodule
