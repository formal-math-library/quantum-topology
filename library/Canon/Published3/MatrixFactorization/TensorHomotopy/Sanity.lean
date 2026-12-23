/-
Tests for the tensor product of factorizations as a functor on homotopy categories.
-/
import Canon.Algebra.Homology.MatrixFactorization.SharedTensor
import Canon.Lemmas.Links3.MatrixFactorization.KoszulTensor
import Canon.Lemmas.Links3.MatrixFactorization.TensorHomotopy
import Canon.Published3.MatrixFactorization.TensorHomotopy

/-!
# Tests for the tensor product of factorizations as a functor

* The ring `R`, as a factorization of `0` in even degree, is a unit.
* The functor is linear in both factors, so `M ⊗ N` is contractible if `M` or `N` is.
* The tensor product with `{a, b}` is made of two copies of the other factor.
* Over a single ring, the tensor product over shared variables of the main library is the same
  functor.
-/

namespace Published3.TensorHomotopySanity

open CategoryTheory Factorization TensorProduct MatrixFactorization.HomotopyCategory.tensorShared

universe u v

variable {R : Type u} [CommRing R] {w₁ w₂ w : R}

/-- The ring as a factorization of zero, in even degree. -/
abbrev unit (R : Type u) [CommRing R] : Duplex.{u} R 0 :=
  ⟨.of R R, .of R PUnit, 0, 0, by simp, by simp⟩

/-- The ring is a unit for the tensor product of modules, also beside a zero module. -/
def lid (P Q : Type u) [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] :
    ((R ⊗[R] P) × (PUnit.{u + 1} ⊗[R] Q)) ≃ₗ[R] P :=
  letI := Unique.mk' (PUnit.{u + 1} ⊗[R] Q)
  LinearEquiv.prodUnique ≪≫ₗ TensorProduct.lid R P

/-- The ring is a unit. -/
def unitIso (N : Duplex.{u} R w) : (unit R).tensorProduct N (zero_add w) ≅ N :=
  have h {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
      (k : P →ₗ[R] Q) (t : R ⊗[R] P) (s : PUnit.{u + 1} ⊗[R] Q) :
      TensorProduct.lid R Q (map .id k t + map (0 : PUnit.{u + 1} →ₗ[R] R) .id s) =
        k (TensorProduct.lid R P t) := by
    rw [Subsingleton.elim s 0, map_zero, add_zero]
    induction t with
    | zero => simp
    | tmul r x => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  isoOfEquiv (lid N.X₀ N.X₁) (lid N.X₁ N.X₀)
    (fun (x : (R ⊗[R] N.X₀) × (PUnit.{u + 1} ⊗[R] N.X₁)) => h N.d₀ x.1 x.2)
    (fun (x : (R ⊗[R] N.X₁) × (PUnit.{u + 1} ⊗[R] N.X₀)) => h N.d₁ x.1 x.2)

/-- The ring is a unit for the tensor product, naturally in the other factor. -/
theorem exists_unit_iso : ∃ e : ∀ N : Duplex.{u} R w,
    (tensorHomotopy (zero_add w)).obj ((Quotient.functor Duplex.homotopic).obj (unit R),
      (Quotient.functor Duplex.homotopic).obj N) ≅ (Quotient.functor Duplex.homotopic).obj N,
    ∀ (N N' : Duplex.{u} R w) (g : N ⟶ N'),
      (tensorHomotopy (zero_add w)).map (Prod.mkHom (𝟙 _)
        ((Quotient.functor Duplex.homotopic).map g)) ≫ (e N').hom =
          (e N).hom ≫ (Quotient.functor Duplex.homotopic).map g := by
  refine ⟨fun N => (Quotient.functor Duplex.homotopic).mapIso (unitIso N), fun N N' g => ?_⟩
  have h {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
      (k : P →ₗ[R] Q) (t : R ⊗[R] P) :
      TensorProduct.lid R Q (map .id k t) = k (TensorProduct.lid R P t) := by
    induction t with
    | zero => simp
    | tmul r x => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  rw [← CategoryTheory.Functor.map_id, tensorHomotopy_map]
  exact congrArg (Quotient.functor Duplex.homotopic).map (show tensorMap (zero_add w) (𝟙 (unit R))
    g ≫ (unitIso N').hom = (unitIso N).hom ≫ g from Duplex.Hom.ext
      (LinearMap.ext fun (x : (R ⊗[R] N.X₀) × (PUnit.{u + 1} ⊗[R] N.X₁)) => h g.f₀ x.1)
      (LinearMap.ext fun (x : (R ⊗[R] N.X₁) × (PUnit.{u + 1} ⊗[R] N.X₀)) => h g.f₁ x.1))

/-- The functor is linear in both factors. -/
theorem map_smul_add (hw : w₁ + w₂ = w) {M M' : Duplex.HomotopyCategory.{v} R w₁}
    {N N' : Duplex.HomotopyCategory.{v} R w₂} (r : R) (f f' : M ⟶ M') (g g' : N ⟶ N') :
    (tensorHomotopy hw).map (Prod.mkHom (r • f + f') g) =
        r • (tensorHomotopy hw).map (Prod.mkHom f g) + (tensorHomotopy hw).map (Prod.mkHom f' g) ∧
      (tensorHomotopy hw).map (Prod.mkHom f (r • g + g')) =
        r • (tensorHomotopy hw).map (Prod.mkHom f g) +
          (tensorHomotopy hw).map (Prod.mkHom f g') := by
  obtain ⟨M⟩ := M
  obtain ⟨M'⟩ := M'
  obtain ⟨N⟩ := N
  obtain ⟨N'⟩ := N'
  obtain ⟨f, rfl⟩ := (Quotient.functor Duplex.homotopic).map_surjective f
  obtain ⟨f', rfl⟩ := (Quotient.functor Duplex.homotopic).map_surjective f'
  obtain ⟨g, rfl⟩ := (Quotient.functor Duplex.homotopic).map_surjective g
  obtain ⟨g', rfl⟩ := (Quotient.functor Duplex.homotopic).map_surjective g'
  have h₁ := tensorHomotopy_map hw (r • f + f') g
  have h₂ := tensorHomotopy_map hw f (r • g + g')
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩ <;> rw [tensorHomotopy_map, tensorHomotopy_map] <;>
    refine congrArg (Quotient.functor Duplex.homotopic).map (Duplex.Hom.ext ?_ ?_)
  · change (map (r • f.f₀ + f'.f₀) g.f₀).prodMap (map (r • f.f₁ + f'.f₁) g.f₁) =
      r • (map f.f₀ g.f₀).prodMap (map f.f₁ g.f₁) + (map f'.f₀ g.f₀).prodMap (map f'.f₁ g.f₁)
    simp only [map_add_left, map_smul_left]
    rfl
  · change (map (r • f.f₀ + f'.f₀) g.f₁).prodMap (map (r • f.f₁ + f'.f₁) g.f₀) =
      r • (map f.f₀ g.f₁).prodMap (map f.f₁ g.f₀) + (map f'.f₀ g.f₁).prodMap (map f'.f₁ g.f₀)
    simp only [map_add_left, map_smul_left]
    rfl
  · change (map f.f₀ (r • g.f₀ + g'.f₀)).prodMap (map f.f₁ (r • g.f₁ + g'.f₁)) =
      r • (map f.f₀ g.f₀).prodMap (map f.f₁ g.f₁) + (map f.f₀ g'.f₀).prodMap (map f.f₁ g'.f₁)
    simp only [map_add_right, map_smul_right]
    rfl
  · change (map f.f₀ (r • g.f₁ + g'.f₁)).prodMap (map f.f₁ (r • g.f₀ + g'.f₀)) =
      r • (map f.f₀ g.f₁).prodMap (map f.f₁ g.f₀) + (map f.f₀ g'.f₁).prodMap (map f.f₁ g'.f₀)
    simp only [map_add_right, map_smul_right]
    rfl

/-- If one factor is contractible, then so is the tensor product. -/
theorem isZero_obj (hw : w₁ + w₂ = w) {M : Duplex.HomotopyCategory.{v} R w₁}
    {N : Duplex.HomotopyCategory.{v} R w₂} (h : Limits.IsZero M ∨ Limits.IsZero N) :
    Limits.IsZero ((tensorHomotopy hw).obj (M, N)) := by
  have h₁ := (map_smul_add hw (-1) (0 : M ⟶ M) 0 (𝟙 N) (𝟙 N)).1
  have h₂ := (map_smul_add hw (-1) (𝟙 M) (𝟙 M) (0 : N ⟶ N) 0).2
  rw [smul_zero, zero_add, neg_smul, one_smul, neg_add_cancel] at h₁ h₂
  refine (Limits.IsZero.iff_id_eq_zero _).2 (((tensorHomotopy hw).map_id (M, N)).symm.trans ?_)
  rcases h with h | h
  · rwa [← (Limits.IsZero.iff_id_eq_zero _).1 h] at h₁
  · rwa [← (Limits.IsZero.iff_id_eq_zero _).1 h] at h₂

/-- The tensor product with `{a, b}` is made of two copies of the other factor. -/
theorem exists_koszulTensor_iso (a b : R) {w' : R} (hw : a * b + w = w') :
    ∃ e : ∀ M : Duplex.{u} R w, (tensorHomotopy hw).obj
        ((Quotient.functor Duplex.homotopic).obj (Duplex.rankOne a b rfl),
          (Quotient.functor Duplex.homotopic).obj M) ≅
        (Quotient.functor Duplex.homotopic).obj (koszulTensor a b hw M),
      ∀ (M N : Duplex.{u} R w) (f : M ⟶ N), ∃ g : koszulTensor a b hw M ⟶ koszulTensor a b hw N,
        g.f₀ = f.f₀.prodMap f.f₁ ∧ g.f₁ = f.f₁.prodMap f.f₀ ∧
        (tensorHomotopy hw).map (Prod.mkHom (𝟙 _) ((Quotient.functor Duplex.homotopic).map f)) ≫
          (e N).hom = (e M).hom ≫ (Quotient.functor Duplex.homotopic).map g := by
  refine ⟨fun M => (Quotient.functor Duplex.homotopic).mapIso (koszulTensorIso a b hw M).symm,
    fun M N f => ⟨(koszulTensorIso a b hw M).hom ≫
      (tensorFunctor hw).map (Prod.mkHom (𝟙 (Duplex.rankOne a b rfl)) f) ≫
        (koszulTensorIso a b hw N).inv, LinearMap.ext fun (x : M.X₀ × M.X₁) => Prod.ext
          (one_smul R (f.f₀ x.1)) (one_smul R (f.f₁ x.2)), LinearMap.ext fun (x : M.X₁ × M.X₀) =>
            Prod.ext (one_smul R (f.f₁ x.1)) (one_smul R (f.f₀ x.2)), ?_⟩⟩
  rw [← CategoryTheory.Functor.map_id, tensorHomotopy_map]
  exact congrArg (Quotient.functor Duplex.homotopic).map
    (Iso.inv_hom_id_assoc (koszulTensorIso a b hw M) _).symm

/-! ### The tensor product over shared variables -/

section SharedTensor

attribute [local instance] tensorModule tensorAlgebra

/-- Over a single ring, the element `a ⊗ b` acts by `a b`. -/
theorem smul_eq {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (x : R ⊗[R] R) (t : P ⊗[R] Q) : x • t = algebraMap (R ⊗[R] R) R x • t := by
  induction x with
  | zero =>
    rw [map_zero, zero_smul]
    exact zero_smul (R ⊗[R] R) t
  | tmul a b =>
    induction t with
    | zero => rw [smul_zero, smul_zero]
    | tmul m n =>
      rw [tmul_smul_tmul, smul_tmul_smul, algebraMap_tmul]
      rfl
    | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  | add x y hx hy => rw [add_smul, map_add, add_smul, hx, hy]

/-- Over a single ring, nothing is completed. -/
noncomputable def completedEquiv (P Q : Type u) [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module R Q] : CompletedTensor R R R R P Q ≃ₗ[R] P ⊗[R] Q :=
  have : IsScalarTower (R ⊗[R] R) R (P ⊗[R] Q) := ⟨fun x r t => by
    rw [smul_eq, smul_smul, Algebra.smul_def]⟩
  let f : CompletedTensor R R R R P Q →ₗ[R] P ⊗[R] Q :=
    LinearMap.liftBaseChange R (LinearMap.id : P ⊗[R] Q →ₗ[R ⊗[R] R] P ⊗[R] Q)
  have hf (m : P) (n : Q) : f (CompletedTensor.tmul 1 m n) = m ⊗ₜ[R] n := one_smul R (m ⊗ₜ[R] n)
  let g : P ⊗[R] Q →ₗ[R] CompletedTensor R R R R P Q := TensorProduct.lift (LinearMap.mk₂ R
    (fun m n => CompletedTensor.tmul (1 : R) m n) (fun _ _ _ => CompletedTensor.tmul_add_mid ..)
    (fun _ _ _ => CompletedTensor.tmul_smul_mid ..) (fun _ _ _ => CompletedTensor.tmul_add_right ..)
    fun _ _ _ => CompletedTensor.tmul_smul_right ..)
  LinearEquiv.ofLinearMap f g (TensorProduct.ext' fun m n => hf m n)
    (CompletedTensor.hom_ext fun m n => congrArg g (hf m n))

theorem completedEquiv_tmul {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module R Q] (m : P) (n : Q) :
    completedEquiv P Q (CompletedTensor.tmul (1 : R) m n) = m ⊗ₜ[R] n :=
  one_smul R (m ⊗ₜ[R] n)

theorem comp_completedEquiv {P Q P' Q' : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module R Q] [AddCommGroup P'] [Module R P'] [AddCommGroup Q'] [Module R Q'] (f : P →ₗ[R] P')
    (g : Q →ₗ[R] Q') (t : CompletedTensor R R R R P Q) :
    completedEquiv P' Q' (CompletedTensor.map R R R R f g t) =
      map f g (completedEquiv P Q t) := by
  have h : (completedEquiv P' Q').toLinearMap ∘ₗ CompletedTensor.map R R R R f g =
      map f g ∘ₗ (completedEquiv P Q).toLinearMap := CompletedTensor.hom_ext fun m n =>
        (completedEquiv_tmul (f m) (g n)).trans (congrArg (map f g) (completedEquiv_tmul m n).symm)
  exact LinearMap.congr_fun h t

/-- Over a single ring, the tensor product over shared variables is the same functor. -/
theorem nonempty_completedTensor_iso (hw : w₁ + w₂ = w) : Nonempty
    (Duplex.completedTensorFunctor.{u} R (RingHom.id R) hw ≅ tensorFunctor.{u} hw) := by
  refine ⟨NatIso.ofComponents (fun P => isoOfEquiv
    ((completedEquiv P.1.X₀ P.2.X₀).prodCongr (completedEquiv P.1.X₁ P.2.X₁))
    ((completedEquiv P.1.X₀ P.2.X₁).prodCongr (completedEquiv P.1.X₁ P.2.X₀))
    (fun x => Prod.ext ((map_add (completedEquiv P.1.X₀ P.2.X₁) _ _).trans (congrArg₂ (· + ·)
        (comp_completedEquiv .id P.2.d₀ x.1) (comp_completedEquiv P.1.d₁ .id x.2)))
      ((map_add (completedEquiv P.1.X₁ P.2.X₀) _ _).trans (congrArg₂ (· + ·)
        (comp_completedEquiv P.1.d₀ .id x.1) ((map_neg (completedEquiv P.1.X₁ P.2.X₀) _).trans
          (congrArg Neg.neg (comp_completedEquiv .id P.2.d₁ x.2))))))
    (fun x => Prod.ext ((map_add (completedEquiv P.1.X₀ P.2.X₀) _ _).trans (congrArg₂ (· + ·)
        (comp_completedEquiv .id P.2.d₁ x.1) (comp_completedEquiv P.1.d₁ .id x.2)))
      ((map_add (completedEquiv P.1.X₁ P.2.X₁) _ _).trans (congrArg₂ (· + ·)
        (comp_completedEquiv P.1.d₀ .id x.1) ((map_neg (completedEquiv P.1.X₁ P.2.X₁) _).trans
          (congrArg Neg.neg (comp_completedEquiv .id P.2.d₀ x.2))))))) fun {P Q} f => Duplex.Hom.ext
      (LinearMap.ext fun x => Prod.ext (comp_completedEquiv f.1.f₀ f.2.f₀ x.1)
        (comp_completedEquiv f.1.f₁ f.2.f₁ x.2))
      (LinearMap.ext fun x => Prod.ext (comp_completedEquiv f.1.f₀ f.2.f₁ x.1)
        (comp_completedEquiv f.1.f₁ f.2.f₀ x.2))⟩

end SharedTensor

end Published3.TensorHomotopySanity
