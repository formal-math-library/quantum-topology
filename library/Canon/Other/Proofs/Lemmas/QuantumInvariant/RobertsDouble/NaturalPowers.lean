import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.CapKill
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.WeightTrace
import Canon.Other.Proofs.Lemmas.Category.FGModuleCat.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Kauffman
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Tilting

/-!
# The Temperley–Lieb category on tensor powers of the natural module

The cap and the cup of the natural module of quantum `sl₂` are a snake pair, so every
Temperley–Lieb morphism with loop value `-(ζ + ζ⁻¹)` has a matrix on the tensor powers of the
natural module, and this matrix is that of a morphism of tilting modules.

## Main definitions

* `Canon.NaturalPowers.power`, `Canon.NaturalPowers.powerBasis`, `Canon.NaturalPowers.powerTensor`
* `Canon.NaturalPowers.powerHom`

## Main results

* `Canon.NaturalPowers.powerHom_comp`, `Canon.NaturalPowers.powerHom_tensor`
* `Canon.NaturalPowers.catTrace_powerHom`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace Canon.NaturalPowers

open LusztigSpecialisation NaturalModule PlanarMatching
open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] (ζ : kˣ)

attribute [local instance] naturalModule naturalScalarTower

/-- The form of the cup. -/
def cupForm : Fin 2 → Fin 2 → k := !![0, -(ζ : k); 1, 0]

/-- The form of the cap. -/
def capForm : Fin 2 → Fin 2 → k := !![0, 1; -((ζ⁻¹ : kˣ) : k), 0]

omit [CharZero k] in
/-- Cap and cup straighten each other. -/
theorem isSnakePair : IsSnakePair (cupForm ζ) (capForm ζ) :=
  ⟨fun x y => by fin_cases x <;> fin_cases y <;> simp [cupForm, capForm],
    fun x y => by fin_cases x <;> fin_cases y <;> simp [cupForm, capForm]⟩

/-- The loop value of the natural module. -/
abbrev loop : k := loopValue (cupForm ζ) (capForm ζ)

omit [CharZero k] in
/-- The loop value is `-(ζ + ζ⁻¹)`. -/
theorem loop_eq : loop ζ = -((ζ : k) + ((ζ⁻¹ : kˣ) : k)) := by
  simp [loop, loopValue, cupForm, capForm]
  ring

/-- The tensor powers of the natural module. -/
def power : ℕ → RankOneTilting ζ
  | 0 => 𝟙_ _
  | n + 1 => power n ⊗ naturalTiltingObject ζ

/-- The colourings of `n + 1` points, split off the last one. -/
def snocEquiv (n : ℕ) : (Fin n → Fin 2) × Fin 2 ≃ (Fin (n + 1) → Fin 2) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 1) => Fin 2)

/-- The basis of pure tensors of basis vectors in a tensor power. -/
def powerBasis : ∀ n, Basis (Fin n → Fin 2) k (power ζ n).obj
  | 0 => Basis.singleton (Fin 0 → Fin 2) k
  | n + 1 => ((powerBasis n).tensorProduct (Pi.basisFun k (Fin 2))).reindex (snocEquiv n)

/-- A pure tensor of basis vectors. -/
theorem powerBasis_snoc {n : ℕ} (s : Fin n → Fin 2) (a : Fin 2) :
    powerBasis ζ (n + 1) (Fin.snoc s a) =
      (powerBasis ζ n s ⊗ₜ[k] (Pi.single a 1 : Fin 2 → k) :) := by
  show ((powerBasis ζ n).tensorProduct (Pi.basisFun k (Fin 2))).reindex (snocEquiv n)
    (snocEquiv n (s, a)) = _
  simp

/-- A morphism of tilting modules as a linear map. -/
abbrev linMap {X Y : RankOneTilting ζ} (f : X ⟶ Y) : X.obj →ₗ[k] Y.obj :=
  f.hom.hom.hom.hom

/-- The matrix of a morphism between tensor powers, its rows indexed by the source. -/
def powerMatrix {n m : ℕ} (f : power ζ n ⟶ power ζ m) :
    Matrix (Fin n → Fin 2) (Fin m → Fin 2) k :=
  (LinearMap.toMatrix (powerBasis ζ n) (powerBasis ζ m) (linMap ζ f)).transpose

/-- A morphism between tensor powers is determined by its matrix. -/
theorem powerMatrix_injective {n m : ℕ} :
    Function.Injective (powerMatrix ζ : (power ζ n ⟶ power ζ m) → _) := fun _ _ h =>
  tilting_hom_ext ζ (LinearMap.congr_fun
    ((LinearMap.toMatrix (powerBasis ζ n) (powerBasis ζ m)).injective
      (Matrix.transpose_injective h)))

/-- The matrix of a composite. -/
theorem powerMatrix_comp {n m l : ℕ} (f : power ζ n ⟶ power ζ m) (g : power ζ m ⟶ power ζ l) :
    powerMatrix ζ (f ≫ g) = powerMatrix ζ f * powerMatrix ζ g := by
  rw [powerMatrix, powerMatrix, powerMatrix, ← Matrix.transpose_mul, ← LinearMap.toMatrix_comp]
  rfl

/-- The matrix of an identity. -/
theorem powerMatrix_id (n : ℕ) : powerMatrix ζ (𝟙 (power ζ n)) = 1 := by
  rw [powerMatrix, show linMap ζ (𝟙 (power ζ n)) = LinearMap.id from rfl, LinearMap.toMatrix_id,
    Matrix.transpose_one]

/-- The matrix is additive. -/
theorem powerMatrix_add {n m : ℕ} (f g : power ζ n ⟶ power ζ m) :
    powerMatrix ζ (f + g) = powerMatrix ζ f + powerMatrix ζ g := by
  rw [powerMatrix, powerMatrix, powerMatrix, ← Matrix.transpose_add, ← map_add]
  rfl

/-- The matrix commutes with scalars. -/
theorem powerMatrix_smul {n m : ℕ} (r : k) (f : power ζ n ⟶ power ζ m) :
    powerMatrix ζ (r • f) = r • powerMatrix ζ f := by
  rw [powerMatrix, powerMatrix, ← Matrix.transpose_smul, ← map_smul]
  rfl

/-- The cap on the last two factors. -/
def capLast (n : ℕ) : power ζ (n + 2) ⟶ power ζ n :=
  (α_ (power ζ n) (naturalTiltingObject ζ) (naturalTiltingObject ζ)).hom ≫
    power ζ n ◁ naturalCap ζ ≫ (ρ_ (power ζ n)).hom

/-- The cup on two new last factors. -/
def cupLast (n : ℕ) : power ζ n ⟶ power ζ (n + 2) :=
  (ρ_ (power ζ n)).inv ≫ power ζ n ◁ naturalCup ζ ≫
    (α_ (power ζ n) (naturalTiltingObject ζ) (naturalTiltingObject ζ)).inv

/-- The entries of the cap on the last two factors. -/
theorem powerMatrix_capLast (n : ℕ) (s t : Fin n → Fin 2) (a b : Fin 2) :
    powerMatrix ζ (capLast ζ n) (Fin.snoc (Fin.snoc s a) b) t =
      capForm ζ a b * if s = t then 1 else 0 := by
  rw [powerMatrix, Matrix.transpose_apply, LinearMap.toMatrix_apply, powerBasis_snoc,
    powerBasis_snoc]
  show (powerBasis ζ n).repr (TensorProduct.rid k (power ζ n).obj (TensorProduct.map LinearMap.id
    (naturalCapMap ζ) (TensorProduct.assoc k (power ζ n).obj (Fin 2 → k) (Fin 2 → k)
      ((powerBasis ζ n s ⊗ₜ (Pi.single a 1 : Fin 2 → k)) ⊗ₜ (Pi.single b 1 : Fin 2 → k))))) t = _
  simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
    TensorProduct.rid_tmul, map_smul, Basis.repr_self, naturalCapMap_tmul]
  fin_cases a <;> fin_cases b <;> simp [capForm, Finsupp.single_apply]
  split_ifs <;> simp

/-- The entries of the cup on two new last factors. -/
theorem powerMatrix_cupLast (n : ℕ) (s t : Fin n → Fin 2) (a b : Fin 2) :
    powerMatrix ζ (cupLast ζ n) s (Fin.snoc (Fin.snoc t a) b) =
      cupForm ζ a b * if s = t then 1 else 0 := by
  rw [powerMatrix, Matrix.transpose_apply, LinearMap.toMatrix_apply]
  show (powerBasis ζ (n + 2)).repr ((TensorProduct.assoc k (power ζ n).obj (Fin 2 → k)
    (Fin 2 → k)).symm (powerBasis ζ n s ⊗ₜ ((1 : k) • naturalCupVector ζ))) _ = _
  have e : ∀ (a : Fin 2) (b : Fin 2), (TensorProduct.assoc k (power ζ n).obj (Fin 2 → k)
      (Fin 2 → k)).symm (powerBasis ζ n s ⊗ₜ ((Pi.single a 1 : Fin 2 → k) ⊗ₜ
        (Pi.single b 1 : Fin 2 → k))) =
      (powerBasis ζ (n + 2) (Fin.snoc (Fin.snoc s a) b) : (power ζ (n + 2)).obj) := fun a b => by
    rw [powerBasis_snoc, powerBasis_snoc]
    rfl
  have hv : naturalCupVector ζ =
      (-(ζ : k)) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ (Pi.single 1 1 : Fin 2 → k)) +
        (Pi.single 1 1 : Fin 2 → k) ⊗ₜ (Pi.single 0 1 : Fin 2 → k) := by
    have hp : (Pi.single 0 1 : Fin 2 → k) = vPos := by
      funext j; fin_cases j <;> simp [vPos]
    have hn : (Pi.single 1 1 : Fin 2 → k) = vNeg := by
      funext j; fin_cases j <;> simp [vNeg]
    rw [hp, hn, naturalCupVector]
  have key : ((TensorProduct.assoc k (power ζ n).obj (Fin 2 → k) (Fin 2 → k)).symm
      (powerBasis ζ n s ⊗ₜ ((1 : k) • naturalCupVector ζ)) : (power ζ (n + 2)).obj) =
      (-(ζ : k)) • powerBasis ζ (n + 2) (Fin.snoc (Fin.snoc s 0) 1) +
        powerBasis ζ (n + 2) (Fin.snoc (Fin.snoc s 1) 0) := by
    rw [one_smul, hv, TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul, e, e]
    rfl
  refine (congrArg (fun z => (powerBasis ζ (n + 2)).repr z (Fin.snoc (Fin.snoc t a) b))
      key).trans ?_
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self,
    Finsupp.single_apply, Fin.snoc_inj, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp [cupForm]

/-- The entries of a morphism next to the natural module. -/
theorem powerMatrix_whiskerRight {n m : ℕ} (f : power ζ n ⟶ power ζ m) (s : Fin n → Fin 2)
    (t : Fin m → Fin 2) (a b : Fin 2) :
    powerMatrix ζ (n := n + 1) (m := m + 1) (f ▷ naturalTiltingObject ζ)
        (Fin.snoc s a) (Fin.snoc t b) = powerMatrix ζ f s t * if a = b then 1 else 0 := by
  unfold powerMatrix
  rw [Matrix.transpose_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, powerBasis_snoc]
  show (((powerBasis ζ m).tensorProduct (Pi.basisFun k (Fin 2))).reindex (snocEquiv m)).repr
    (linMap ζ f (powerBasis ζ n s) ⊗ₜ (Pi.single a 1 : Fin 2 → k)) (snocEquiv m (t, b)) = _
  simp [Pi.single_apply, eq_comm, mul_comm]

omit [CharZero k] in
omit [CharZero k] in
/-- The matrix of a cap on the two last points. -/
theorem weightMatrix_capAt_last (c d : Fin 2 → Fin 2 → k) (n : ℕ) (s t : Fin n → Fin 2)
    (a b : Fin 2) :
    weightMatrix c d (capAt (Fin.last n))
        (Fin.snoc (Fin.snoc s a) b) t = d a b * if s = t then 1 else 0 := by
  rw [capAt, weightMatrix_insertCap, weightMatrix_id, Matrix.one_apply]
  have h0 : skipEquiv (Fin.last n) (Sum.inl 0) = (Fin.last n).castSucc := Fin.ext (by simp)
  have h1 : skipEquiv (Fin.last n) (Sum.inl 1) = Fin.last (n + 1) := Fin.ext (by simp)
  have hr : ∀ j : Fin n, skipEquiv (Fin.last n) (Sum.inr j) = j.castSucc.castSucc := fun j =>
    Fin.ext (by simp)
  simp only [h0, h1, hr, Fin.snoc_castSucc, Fin.snoc_last]

omit [CharZero k] in
/-- The matrix of a cap away from the last point. -/
theorem weightMatrix_capAt_castSucc (c d : Fin 2 → Fin 2 → k) {n : ℕ} (i : Fin (n + 1))
    (s : Fin (n + 2) → Fin 2)
    (t : Fin n → Fin 2) (a b : Fin 2) :
    weightMatrix c d (capAt (n := n + 1) i.castSucc)
        (Fin.snoc s a) (Fin.snoc t b) =
      weightMatrix c d (capAt i) s t * if a = b then 1 else 0 := by
  rw [capAt, capAt, weightMatrix_insertCap, weightMatrix_insertCap, weightMatrix_id,
    weightMatrix_id, Matrix.one_apply, Matrix.one_apply]
  have hl : ∀ u : Fin 2,
      skipEquiv (n := n + 1) i.castSucc (Sum.inl u) = (skipEquiv i (Sum.inl u)).castSucc :=
    fun u => Fin.ext (by simp)
  have hr : ∀ j : Fin n, skipEquiv (n := n + 1) i.castSucc (Sum.inr j.castSucc) =
      (skipEquiv i (Sum.inr j)).castSucc := fun j => Fin.ext (by simp)
  have hlast : skipEquiv (n := n + 1) i.castSucc (Sum.inr (Fin.last n)) = Fin.last (n + 2) :=
    Fin.ext (by simp; omega)
  have e : (fun j => (Fin.snoc s a : Fin (n + 3) → Fin 2)
      (skipEquiv (n := n + 1) i.castSucc (Sum.inr j))) =
      Fin.snoc (fun j => s (skipEquiv i (Sum.inr j))) a := by
    funext j
    induction j using Fin.lastCases with
    | last => simp [hlast]
    | cast j => simp [hr]
  rw [e]
  simp only [hl, Fin.snoc_castSucc, Fin.snoc_inj, mul_assoc, ite_zero_mul_ite_zero, mul_one]

/-- The matrices of the morphisms between two tensor powers. -/
def powerMatrices (n m : ℕ) : Submodule k (Matrix (Fin n → Fin 2) (Fin m → Fin 2) k) where
  carrier := Set.range (powerMatrix ζ (n := n) (m := m))
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, powerMatrix_add ζ f g⟩
  zero_mem' := ⟨0, by simpa using powerMatrix_smul ζ (0 : k) (0 : power ζ n ⟶ power ζ m)⟩
  smul_mem' := by
    rintro r _ ⟨f, rfl⟩
    exact ⟨r • f, powerMatrix_smul ζ r f⟩

/-- Every cap, and its mirror cup, is a morphism of tensor powers. -/
theorem weightMatrix_capAt_mem : ∀ {n : ℕ} (i : Fin (n + 1)),
    weightMatrix (cupForm ζ) (capForm ζ) (capAt i) ∈ powerMatrices ζ (n + 2) n ∧
      weightMatrix (cupForm ζ) (capForm ζ) (cupAt i) ∈ powerMatrices ζ n (n + 2) := by
  intro n
  have hlast : ∀ n, weightMatrix (cupForm ζ) (capForm ζ) (capAt (Fin.last n)) ∈
      powerMatrices ζ (n + 2) n ∧
        weightMatrix (cupForm ζ) (capForm ζ) (cupAt (Fin.last n)) ∈ powerMatrices ζ n (n + 2) := by
    intro n
    refine ⟨⟨capLast ζ n, ?_⟩, ⟨cupLast ζ n, ?_⟩⟩
    · ext s t
      rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self (Fin.init s), powerMatrix_capLast,
        weightMatrix_capAt_last]
    · ext s t
      rw [← Fin.snoc_init_self t, ← Fin.snoc_init_self (Fin.init t), powerMatrix_cupLast, cupAt,
        weightMatrix_reflect, Matrix.transpose_apply, weightMatrix_capAt_last]
      simp [eq_comm]
  induction n with
  | zero =>
    intro i
    induction i using Fin.lastCases with
    | last => exact hlast 0
    | cast i => exact i.elim0
  | succ n ih =>
    intro i
    induction i using Fin.lastCases with
    | last => exact hlast (n + 1)
    | cast i =>
      obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := ih i
      refine ⟨⟨f ▷ naturalTiltingObject ζ, ?_⟩, ⟨g ▷ naturalTiltingObject ζ, ?_⟩⟩
      · ext s t
        rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self t, powerMatrix_whiskerRight, hf,
          weightMatrix_capAt_castSucc]
      · ext s t
        rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self t, powerMatrix_whiskerRight, hg]
        simp only [cupAt, weightMatrix_reflect, Matrix.transpose_apply]
        rw [weightMatrix_capAt_castSucc]
        simp [eq_comm]

/-- The matrices of morphisms are closed under products. -/
theorem powerMatrices_mul {n m l : ℕ} {M : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k}
    {N : Matrix (Fin m → Fin 2) (Fin l → Fin 2) k} (hM : M ∈ powerMatrices ζ n m)
    (hN : N ∈ powerMatrices ζ m l) : M * N ∈ powerMatrices ζ n l := by
  obtain ⟨f, rfl⟩ := hM
  obtain ⟨g, rfl⟩ := hN
  exact ⟨f ≫ g, powerMatrix_comp ζ f g⟩

/-- Every matching is a morphism of tensor powers. -/
theorem weightMatrix_mem {n m : ℕ} (D : PlanarMatching n m) :
    weightMatrix (cupForm ζ) (capForm ζ) D ∈ powerMatrices ζ n m := by
  induction hN : n + m using Nat.strong_induction_on generalizing n m with
  | _ N ih =>
    by_cases hb : ∃ a b : Fin n, D.partner (Sum.inl a) = Sum.inl b
    · obtain ⟨a, b, hab⟩ := hb
      obtain ⟨i, i', hi, hD⟩ := D.exists_adjacent_of_partner_eq_inl hab
      obtain ⟨n, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
      obtain ⟨D', rfl⟩ := D.exists_eq_insertCap ⟨i, by omega⟩ (by
        rw [show (⟨i, _⟩ : Fin (n + 1)).castSucc = i from Fin.ext rfl,
          show (⟨i, _⟩ : Fin (n + 1)).succ = i' from Fin.ext hi.symm, hD])
      rw [← weightMatrix_capAt_mul]
      exact powerMatrices_mul ζ (weightMatrix_capAt_mem ζ _).1 (ih (n + m) (by omega) D' rfl)
    · by_cases ht : ∃ a b : Fin m, D.partner (Sum.inr a) = Sum.inr b
      · obtain ⟨a, b, hab⟩ := ht
        obtain ⟨i, i', hi, hD⟩ :=
          D.reflect.exists_adjacent_of_partner_eq_inl (a := a) (b := b) (by simp [hab])
        obtain ⟨m, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
        obtain ⟨D', hD'⟩ := D.reflect.exists_eq_insertCap ⟨i, by omega⟩ (by
          rw [show (⟨i, _⟩ : Fin (m + 1)).castSucc = i from Fin.ext rfl,
            show (⟨i, _⟩ : Fin (m + 1)).succ = i' from Fin.ext hi.symm, hD])
        have h : weightMatrix (cupForm ζ) (capForm ζ) D =
            weightMatrix (cupForm ζ) (capForm ζ) D'.reflect *
              weightMatrix (cupForm ζ) (capForm ζ) (cupAt ⟨i, by omega⟩) := by
          rw [← reflect_reflect D, hD', cupAt, weightMatrix_reflect, weightMatrix_reflect,
            weightMatrix_reflect, ← Matrix.transpose_mul, weightMatrix_capAt_mul]
        rw [h]
        exact powerMatrices_mul ζ (ih (n + m) (by omega) D'.reflect rfl)
          (weightMatrix_capAt_mem ζ _).2
      · obtain rfl : n = m := by
          rcases lt_trichotomy n m with hlt | heq | hgt
          · obtain ⟨a, b, -, hab⟩ := D.reflect.exists_adjacent_of_lt hlt
            exact absurd ⟨a, b, by simpa using congrArg Sum.swap hab⟩ ht
          · exact heq
          · obtain ⟨a, b, -, hab⟩ := D.exists_adjacent_of_lt hgt
            exact absurd ⟨a, b, hab⟩ hb
        obtain rfl : D = PlanarMatching.id n := by
          by_contra hne
          obtain ⟨a, b, -, hab⟩ := D.exists_adjacent_of_ne_id hne
          exact hb ⟨a, b, hab⟩
        exact ⟨𝟙 _, by rw [powerMatrix_id, weightMatrix_id]⟩

/-- The morphism of tensor powers of a Temperley–Lieb morphism. -/
def powerHom {n m : ℕ} :
    (TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) m) →ₗ[k] (power ζ n ⟶ power ζ m) :=
  (TL.basis (loop ζ) n m).constr k fun D => (weightMatrix_mem ζ D).choose

/-- The matrix of the morphism of a Temperley–Lieb morphism is its matrix. -/
theorem powerMatrix_powerHom {n m : ℕ} (f : TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) m) :
    powerMatrix ζ (powerHom ζ f) = TL.weightMap (cupForm ζ) (capForm ζ) f := by
  let P : (power ζ n ⟶ power ζ m) →ₗ[k] Matrix (Fin n → Fin 2) (Fin m → Fin 2) k :=
    { toFun := powerMatrix ζ, map_add' := powerMatrix_add ζ, map_smul' := powerMatrix_smul ζ }
  refine LinearMap.congr_fun (f := P.comp (powerHom ζ))
    (g := TL.weightMap (cupForm ζ) (capForm ζ)) ((TL.basis (loop ζ) n m).ext fun D => ?_) f
  rw [LinearMap.comp_apply, powerHom, Basis.constr_basis, TL.basis_apply, TL.weightMap_diagram]
  exact (weightMatrix_mem ζ D).choose_spec

/-- Composites go to composites. -/
theorem powerHom_comp {n m l : ℕ} (f : TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) m)
    (g : TLCat.of (loop ζ) m ⟶ TLCat.of (loop ζ) l) :
    powerHom ζ (f ≫ g) = powerHom ζ f ≫ powerHom ζ g :=
  powerMatrix_injective ζ (by
    rw [powerMatrix_comp, powerMatrix_powerHom, powerMatrix_powerHom, powerMatrix_powerHom,
      TL.weightMap_comp (isSnakePair ζ)])

/-- Identities go to identities. -/
theorem powerHom_id (n : ℕ) : powerHom ζ (𝟙 (TLCat.of (loop ζ) n)) = 𝟙 (power ζ n) :=
  powerMatrix_injective ζ (by
    rw [powerMatrix_id, powerMatrix_powerHom, ← TL.diagram_id, TL.weightMap_diagram,
      weightMatrix_id])

/-- Equality morphisms go to equality morphisms. -/
theorem powerHom_eqToHom {n m : ℕ} (h : n = m) :
    powerHom ζ (eqToHom (TL.of_congr h)) = eqToHom (congrArg (power ζ) h) := by
  subst h
  exact powerHom_id ζ n

/-- A morphism on the basis, in coordinates. -/
theorem linMap_powerBasis {n m : ℕ} (f : power ζ n ⟶ power ζ m) (s : Fin n → Fin 2) :
    linMap ζ f (powerBasis ζ n s) = ∑ t, powerMatrix ζ f s t • powerBasis ζ m t := by
  simp only [powerMatrix, Matrix.transpose_apply, LinearMap.toMatrix_apply]
  exact ((powerBasis ζ m).sum_repr _).symm

/-- Two tensor powers side by side are one. -/
def powerTensor (n : ℕ) : ∀ m, power ζ n ⊗ power ζ m ≅ power ζ (n + m)
  | 0 => ρ_ (power ζ n)
  | m + 1 => (α_ (power ζ n) (power ζ m) (naturalTiltingObject ζ)).symm ≪≫
      whiskerRightIso (powerTensor n m) (naturalTiltingObject ζ)

/-- The identification of two tensor powers side by side appends pure tensors. -/
theorem powerTensor_hom_tmul (n : ℕ) : ∀ (m : ℕ) (s : Fin n → Fin 2) (t : Fin m → Fin 2),
    linMap ζ (powerTensor ζ n m).hom (powerBasis ζ n s ⊗ₜ[k] powerBasis ζ m t) =
      powerBasis ζ (n + m) (Fin.append s t)
  | 0, s, t => by
    rw [Subsingleton.elim t Fin.elim0, Fin.append_elim0]
    show TensorProduct.rid k (power ζ n).obj
      (powerBasis ζ n s ⊗ₜ[k] (Basis.singleton (Fin 0 → Fin 2) k Fin.elim0)) = _
    simp
  | m + 1, s, t => by
    obtain ⟨t', a, rfl⟩ : ∃ t' a, t = Fin.snoc t' a :=
      ⟨Fin.init t, t (Fin.last m), (Fin.snoc_init_self t).symm⟩
    rw [Fin.append_snoc]
    refine Eq.trans ?_ (powerBasis_snoc ζ (n := n + m) (Fin.append s t') a).symm
    refine (congrArg (fun v => linMap ζ (powerTensor ζ n (m + 1)).hom (powerBasis ζ n s ⊗ₜ[k] v))
      (powerBasis_snoc ζ t' a)).trans ?_
    rw [← powerTensor_hom_tmul n m s t']
    rfl

/-- The tensor product of two morphisms of tensor powers is that of their Temperley–Lieb
morphisms side by side. -/
theorem powerHom_tensor {n m n' m' : ℕ} (f : TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) m)
    (g : TLCat.of (loop ζ) n' ⟶ TLCat.of (loop ζ) m') :
    (powerHom ζ f ⊗ₘ powerHom ζ g) ≫ (powerTensor ζ m m').hom =
      (powerTensor ζ n n').hom ≫ powerHom ζ (TL.tensorHom (loop ζ) f g) := by
  refine tilting_hom_ext ζ (LinearMap.congr_fun
    (((powerBasis ζ n).tensorProduct (powerBasis ζ n')).ext fun ⟨s, s'⟩ => ?_))
  rw [Basis.tensorProduct_apply]
  show linMap ζ (powerTensor ζ m m').hom
      (linMap ζ (powerHom ζ f) (powerBasis ζ n s) ⊗ₜ[k]
        linMap ζ (powerHom ζ g) (powerBasis ζ n' s')) =
    linMap ζ (powerHom ζ (TL.tensorHom (loop ζ) f g))
      (linMap ζ (powerTensor ζ n n').hom (powerBasis ζ n s ⊗ₜ[k] powerBasis ζ n' s'))
  rw [powerTensor_hom_tmul, linMap_powerBasis, linMap_powerBasis, linMap_powerBasis,
    TensorProduct.sum_tmul, map_sum, PlanarMatching.sum_append]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [TensorProduct.smul_tmul_smul, map_smul, powerTensor_hom_tmul, powerMatrix_powerHom,
    powerMatrix_powerHom, powerMatrix_powerHom, TL.weightMap_tensorHom]

/-- The weights of the two basis vectors of the natural module under the pivotal element. -/
def pivotWeight : Fin 2 → k := ![(ζ : k), ((ζ⁻¹ : kˣ) : k)]

/-- The pivotal element acts diagonally on pure tensors of basis vectors. -/
theorem pivotalElement_powerBasis : ∀ (n : ℕ) (s : Fin n → Fin 2),
    (power ζ n).obj.action (pivotalElement (typeA 1) ζ) (powerBasis ζ n s) =
      (∏ i, pivotWeight ζ (s i)) • powerBasis ζ n s
  | 0, s => by
    show Coalgebra.counit (R := k) (pivotalElement (typeA 1) ζ) • (powerBasis ζ 0 s : k) = _
    rw [(isPivotalElement_pivotalElement (k := k) (ζ := ζ)
      (CartanDatum.TypeA.isFiniteType (m := 1))).isGroupLikeElem.counit_eq_one]
    simp
  | n + 1, s => by
    obtain ⟨t, a, rfl⟩ : ∃ t a, s = Fin.snoc t a :=
      ⟨Fin.init s, s (Fin.last n), (Fin.snoc_init_self s).symm⟩
    refine (congrArg ((power ζ (n + 1)).obj.action (pivotalElement (typeA 1) ζ))
      (powerBasis_snoc ζ t a)).trans ?_
    refine Eq.trans ?_ (congrArg (fun v => (∏ i, pivotWeight ζ ((Fin.snoc t a : _ → Fin 2) i)) • v)
      (powerBasis_snoc ζ t a).symm)
    have htmul : ∀ (x : (power ζ n).obj) (y : naturalModuleObject ζ),
        FinDimModule.tensorAction (power ζ n).obj (naturalModuleObject ζ)
            (pivotalElement (typeA 1) ζ) (x ⊗ₜ[k] y) =
          (power ζ n).obj.action (pivotalElement (typeA 1) ζ) x ⊗ₜ[k]
            (naturalModuleObject ζ).action (pivotalElement (typeA 1) ζ) y := fun x y => by
      simp [FinDimModule.tensorAction, Module.endTensorEndAlgHom_apply,
        (isPivotalElement_pivotalElement (k := k) (ζ := ζ)
          (CartanDatum.TypeA.isFiniteType (m := 1))).isGroupLikeElem.comul_eq_tmul_self]
    refine (htmul (powerBasis ζ n t) (Pi.single a 1 : Fin 2 → k)).trans ?_
    rw [pivotalElement_powerBasis n t, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hK : (naturalModuleObject ζ).action (pivotalElement (typeA 1) ζ)
        (Pi.single a 1 : Fin 2 → k) = pivotWeight ζ a • (Pi.single a 1 : Fin 2 → k) := by
      fin_cases a
      · have e : (Pi.single 0 1 : Fin 2 → k) = vPos := by funext j; fin_cases j <;> simp [vPos]
        simp only [Fin.zero_eta, e]
        refine (pivotalElement_smul_of_mem (vPos_mem ζ)).trans ?_
        simp [pivotWeight]
      · have e : (Pi.single 1 1 : Fin 2 → k) = vNeg := by funext j; fin_cases j <;> simp [vNeg]
        simp only [Fin.mk_one, e]
        refine (pivotalElement_smul_of_mem (vNeg_mem ζ)).trans ?_
        simp [pivotWeight]
    refine (congrArg (_ ⊗ₜ[k] ·) hK).trans ?_
    exact TensorProduct.smul_tmul_smul _ _ (powerBasis ζ n t) (Pi.single a 1 : Fin 2 → k)

attribute [local instance] rankOneRightRigid rankOnePivotal

/-- The categorical trace of the image of an endomorphism is its closure trace, signed by the
parity of the number of strands. -/
theorem catTrace_powerHom {n : ℕ} (f : TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) n) :
    catTrace (powerHom ζ f) = ((-1) ^ n * TL.closureTrace f) • 𝟙 (𝟙_ (RankOneTilting ζ)) := by
  let X := (power ζ n).obj
  let g : X ⟶ X := (powerHom ζ f).hom
  let K : X →ₗ[k] X := X.action (pivotalElement (typeA 1) ζ)
  refine ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
    LinearMap.ext_ring ?_
  refine (FGModuleCatPivotal.catTrace_eq_trace k X.toFGModuleCat
    (FGModuleCat.ofHom (K ∘ₗ linMap ζ (powerHom ζ f)))).trans ?_
  show LinearMap.trace k X (K ∘ₗ linMap ζ (powerHom ζ f)) =
    ((-1) ^ n * TL.closureTrace f) * (1 : k)
  rw [mul_one, TL.closureTrace_eq_sum_weightMap (isSnakePair ζ) (w := fun a => -pivotWeight ζ a)
      (fun x y => by fin_cases x <;> fin_cases y <;> simp [cupForm, capForm, pivotWeight]),
    LinearMap.trace_eq_matrix_trace k (powerBasis ζ n), Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, linMap_powerBasis,
    map_sum]
  simp only [K, X, map_smul, pivotalElement_powerBasis, powerMatrix_powerHom, map_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_left_comm ((-1 : k) ^ n), ← mul_assoc ((-1 : k) ^ n), ← mul_pow]
  simp

end Canon.NaturalPowers

end
