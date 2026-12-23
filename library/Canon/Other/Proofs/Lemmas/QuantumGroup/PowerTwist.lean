import Canon.Other.Proofs.Lemmas.Algebra.LoopCrossing
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorPower
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Full twists and colour projections on the first factors of a tensor power

An endomorphism `c` of `Y ⊗ Y` at neighbouring factors of `Y^{⊗N}` gives the full twist of the
first `m` factors, the product of their double crossings, and endomorphisms of `Y` give projections
on colours of the first factors. Neither acts on later factors.

## Main definitions

* `Canon.WeightRepresentation.prefixTwist`: the full twist of the first places.
* `Canon.WeightRepresentation.prefixColour`: the projection on colours of the first places.
* `Canon.WeightRepresentation.prefixLoop`: the double crossing of the first place of `Z` round `L`.
* `Canon.WeightRepresentation.prefixIncl`, `Canon.WeightRepresentation.prefixRet`: the inclusion of
  `L ⊗ Z^{⊗m}` in `Y^{⊗(m+1)}` by inclusions of the summands and its inverse on the left.

## Main results

* `Canon.WeightRepresentation.prefixIncl_comp_prefixTwist`: the full twist as loops round `L`.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon

universe u v w

/-- If each family of elements sums to one, so do the ordered products of their choices. -/
theorem sum_prod_ofFn_eq_one {A R : Type*} [Semiring A] [Fintype R] [DecidableEq R] :
    ∀ {m : ℕ} (f : Fin m → R → A), (∀ i, ∑ r, f i r = 1) →
      ∑ r : Fin m → R, (List.ofFn fun i => f i (r i)).prod = 1
  | 0, f, _ => by simp
  | m + 1, f, hf => by
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => R).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons]
    rw [← hf 0]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, sum_prod_ofFn_eq_one (fun i => f i.succ) fun i => hf i.succ, mul_one]

namespace WeightRepresentation

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {RD : RootDatum D X}
  {k : Type u} [CommRing k] {q : kˣ} {Y : WeightRepresentation RD q}

variable (Y) in
/-- Morphisms of a weight representation to itself as linear maps. -/
def endHom : CategoryTheory.End Y →ₐ[k] Module.End k Y.space where
  toFun f := f.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable (Y) in
/-- A morphism on the left factor. -/
def tensorRightHom (U : WeightRepresentation RD q) :
    CategoryTheory.End U →ₐ[k] CategoryTheory.End (U.tensor Y) where
  toFun f := tensorHom f (𝟙 Y)
  map_one' := hom_ext TensorProduct.map_id
  map_mul' _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  map_zero' := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.zero_tmul _ _)
  map_add' _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.add_tmul _ _ _)
  commutes' r := hom_ext (TensorProduct.ext' fun _ _ => (TensorProduct.smul_tmul' r _ _).symm)

/-- The morphisms at neighbouring places as a sequence. -/
def pairSeq (c : Y.tensor Y ⟶ Y.tensor Y) (N i : ℕ) : CategoryTheory.End (Y.tensorPower N) :=
  if h : i + 1 < N then powerPair c N i h else 1

/-- The morphisms at single places as a sequence. -/
def singleSeq (f : Y ⟶ Y) (N i : ℕ) : CategoryTheory.End (Y.tensorPower N) :=
  if h : i < N then powerSingle f N i h else 1

/-- The full twist of the first `m` places. -/
def prefixTwist (c : Y.tensor Y ⟶ Y.tensor Y) (N m : ℕ) : CategoryTheory.End (Y.tensorPower N) :=
  ((List.range m).map (doubleCrossing (pairSeq c N))).prod

variable {R' : Type*} (g : R' → (Y ⟶ Y))

/-- The projection on colours of the first places. -/
def prefixColour (N : ℕ) {m : ℕ} (r : Fin m → R') : CategoryTheory.End (Y.tensorPower N) :=
  (List.ofFn fun i : Fin m => singleSeq (g (r i)) N i).prod

section Stable

variable (c : Y.tensor Y ⟶ Y.tensor Y) {m N : ℕ}

theorem pairSeq_succ {i : ℕ} (h : i + 1 < N) :
    pairSeq c (N + 1) i = tensorRightHom Y (Y.tensorPower N) (pairSeq c N i) := by
  rw [pairSeq, pairSeq, dif_pos h, dif_pos (by omega)]
  obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  exact dif_neg (by omega)

theorem pairSeq_sq_succ {i : ℕ} (h : i + 1 < N) :
    pairSeq c (N + 1) i * pairSeq c (N + 1) i =
      tensorRightHom Y (Y.tensorPower N) (pairSeq c N i * pairSeq c N i) :=
  ((congrArg₂ (· * ·) (pairSeq_succ c h) (pairSeq_succ c h)).trans
    (map_mul (tensorRightHom Y (Y.tensorPower N)) _ _).symm)

theorem singleSeq_succ (f : Y ⟶ Y) {i : ℕ} (h : i < N) :
    singleSeq f (N + 1) i = tensorRightHom Y (Y.tensorPower N) (singleSeq f N i) := by
  rw [singleSeq, singleSeq, dif_pos h, dif_pos (by omega)]
  exact dif_neg (by omega)

theorem powerSingle_succ_self (f : Y ⟶ Y) (N : ℕ) :
    powerSingle f (N + 1) N N.lt_succ_self = tensorHom (𝟙 (Y.tensorPower N)) f :=
  dif_pos rfl

theorem powerSingle_succ (f : Y ⟶ Y) {N i : ℕ} (h : i < N) :
    powerSingle f (N + 1) i (by omega) = tensorRightHom Y (Y.tensorPower N) (powerSingle f N i h) :=
  dif_neg (by omega)

/-- Morphisms at one place add as the morphisms do. -/
theorem powerSingle_sum {ι : Type*} (t : Finset ι) (f : ι → (Y ⟶ Y)) :
    ∀ (N i : ℕ) (h : i < N), powerSingle (∑ j ∈ t, f j) N i h = ∑ j ∈ t, powerSingle (f j) N i h
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    rcases eq_or_ne i N with rfl | e
    · simp only [powerSingle_succ_self]
      exact map_sum (AddMonoidHom.mk' (fun f => tensorHom (𝟙 (Y.tensorPower i)) f) fun a b =>
        hom_ext (TensorProduct.map_add_right _ _ _)) f t
    · have hi : i < N := by omega
      simp only [powerSingle_succ _ hi]
      rw [powerSingle_sum t f N i hi]
      exact map_sum (tensorRightHom Y (Y.tensorPower N)) _ t

theorem powerSingle_id : ∀ (N i : ℕ) (h : i < N), powerSingle (𝟙 Y) N i h = 𝟙 _
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    rcases eq_or_ne i N with rfl | e
    · exact (powerSingle_succ_self _ i).trans (hom_ext TensorProduct.map_id)
    · rw [powerSingle_succ _ (show i < N by omega), powerSingle_id N i (by omega)]
      exact map_one (tensorRightHom Y (Y.tensorPower N))

/-- The projections on colours sum to the identity. -/
theorem sum_prefixColour [Fintype R'] (hg : ∑ r, g r = 𝟙 Y) (h : m ≤ N) :
    ∑ r : Fin m → R', prefixColour g N r = 1 := by
  classical
  refine sum_prod_ofFn_eq_one (fun (i : Fin m) r => singleSeq (g r) N i) fun i => ?_
  simp only [singleSeq, dif_pos (show (i : ℕ) < N by omega)]
  exact (powerSingle_sum Finset.univ g N i (by omega)).symm.trans (by rw [hg, powerSingle_id]; rfl)

end Stable

section Compression

variable {L Z : WeightRepresentation RD q} (iL : L ⟶ Y) (iZ : Z ⟶ Y) (pL : Y ⟶ L) (pZ : Y ⟶ Z)

/-- The inclusion of `L ⊗ Z^{⊗m}` in `Y^{⊗(m+1)}`. -/
def prefixIncl : ∀ m, L.tensor (Z.tensorPower m) ⟶ Y.tensorPower (m + 1)
  | 0 => (rightUnitor L).hom ≫ iL ≫ (leftUnitor Y).inv
  | m + 1 => (associator L (Z.tensorPower m) Z).inv ≫ tensorHom (prefixIncl m) iZ

/-- The projection of `Y^{⊗(m+1)}` on `L ⊗ Z^{⊗m}`. -/
def prefixRet : ∀ m, Y.tensorPower (m + 1) ⟶ L.tensor (Z.tensorPower m)
  | 0 => (leftUnitor Y).hom ≫ pL ≫ (rightUnitor L).inv
  | m + 1 => tensorHom (prefixRet m) pZ ≫ (associator L (Z.tensorPower m) Z).hom

variable {iL iZ pL pZ} (hL : iL ≫ pL = 𝟙 L) (hZ : iZ ≫ pZ = 𝟙 Z)
include hL hZ

/-- The projection inverts the inclusion. -/
theorem prefixIncl_comp_prefixRet : ∀ m, prefixIncl iL iZ m ≫ prefixRet pL pZ m = 𝟙 _
  | 0 => by
    refine (?_ : ((rightUnitor L).hom ≫ iL ≫ (leftUnitor Y).inv) ≫
      (leftUnitor Y).hom ≫ pL ≫ (rightUnitor L).inv = 𝟙 _)
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hL,
      Iso.hom_inv_id]
  | m + 1 => by
    have e : tensorHom (prefixIncl iL iZ m) iZ ≫ tensorHom (prefixRet pL pZ m) pZ = 𝟙 _ :=
      hom_ext (TensorProduct.ext' fun a b => by
        have h₁ := congrArg (fun f => f.toLinearMap a) (prefixIncl_comp_prefixRet m)
        have h₂ := congrArg (fun f => f.toLinearMap b) hZ
        simp only [comp_toLinearMap, id_toLinearMap, LinearMap.comp_apply,
          LinearMap.id_apply] at h₁ h₂
        show (prefixRet pL pZ m).toLinearMap ((prefixIncl iL iZ m).toLinearMap a) ⊗ₜ[k]
          pZ.toLinearMap (iZ.toLinearMap b) = a ⊗ₜ b
        rw [h₁, h₂])
    refine (?_ : ((associator L (Z.tensorPower m) Z).inv ≫ tensorHom (prefixIncl iL iZ m) iZ) ≫
      tensorHom (prefixRet pL pZ m) pZ ≫ (associator L (Z.tensorPower m) Z).hom = 𝟙 _)
    simp only [Category.assoc, reassoc_of% e, Iso.inv_hom_id]

end Compression

section Letters

variable {L Z : WeightRepresentation RD q}

variable (L) in
/-- A morphism on the right factor. -/
def tensorLeftHom (U : WeightRepresentation RD q) :
    CategoryTheory.End U →ₐ[k] CategoryTheory.End (L.tensor U) where
  toFun f := tensorHom (𝟙 L) f
  map_one' := hom_ext TensorProduct.map_id
  map_mul' _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  map_zero' := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_zero _ _)
  map_add' _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_add _ _ _)
  commutes' r := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_smul r _ _)

variable (L) in
/-- A morphism on `L` and the factors before the last one. -/
def tensorAssocHom (U W : WeightRepresentation RD q) :
    CategoryTheory.End (L.tensor U) →ₐ[k] CategoryTheory.End (L.tensor (U.tensor W)) where
  toFun f := (associator L U W).inv ≫ tensorRightHom W (L.tensor U) f ≫ (associator L U W).hom
  map_one' := by
    rw [map_one]
    exact (congrArg ((associator L U W).inv ≫ ·) (Category.id_comp _)).trans
      (associator L U W).inv_hom_id
  map_mul' f g := by
    rw [map_mul]
    simp only [CategoryTheory.End.mul_def, Category.assoc, Iso.hom_inv_id_assoc]
  map_zero' := by simp only [map_zero, Limits.zero_comp, Limits.comp_zero]
  map_add' f g := by
    rw [map_add]
    exact (congrArg ((associator L U W).inv ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
      (Preadditive.comp_add _ _ _ _ _ _)
  commutes' r := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    refine (congrArg ((associator L U W).inv ≫ ·) (Linear.smul_comp _ _ _ r _ _)).trans
      ((Linear.comp_smul _ _ _ _ r _).trans (congrArg (r • ·) ?_))
    exact (congrArg ((associator L U W).inv ≫ ·) (Category.id_comp _)).trans
      (associator L U W).inv_hom_id

variable (iL : L ⟶ Y) (iZ : Z ⟶ Y) (pL : Y ⟶ L) (pZ : Y ⟶ Z)

/-- The double crossing of the first factor of `Z^{⊗n}` round `L`, compressed from `Y^{⊗(n+1)}`. -/
def prefixLoop (c : Y.tensor Y ⟶ Y.tensor Y) (n : ℕ) :
    CategoryTheory.End (L.tensor (Z.tensorPower n)) :=
  prefixIncl iL iZ n ≫ (pairSeq c (n + 1) 0 * pairSeq c (n + 1) 0) ≫ prefixRet pL pZ n

variable {iL iZ pL pZ} {c : Y.tensor Y ⟶ Y.tensor Y}

/-- Intertwining passes to products. -/
theorem comp_mul_intertwine {A B : WeightRepresentation RD q} {e : A ⟶ B}
    {a a' : CategoryTheory.End A} {b b' : CategoryTheory.End B} (h : e ≫ b = a ≫ e)
    (h' : e ≫ b' = a' ≫ e) : e ≫ (b * b') = (a * a') ≫ e := by
  simp only [CategoryTheory.End.mul_def, reassoc_of% h', h, Category.assoc]

/-- Intertwining passes to products of lists. -/
theorem comp_list_prod_intertwine {A B : WeightRepresentation RD q} (e : A ⟶ B) {ι : Type*}
    (a : ι → CategoryTheory.End A) (b : ι → CategoryTheory.End B) :
    ∀ l : List ι, (∀ i ∈ l, e ≫ b i = a i ≫ e) → e ≫ (l.map b).prod = (l.map a).prod ≫ e
  | [], _ => (Category.comp_id e).trans (Category.id_comp e).symm
  | i :: l, h => by
    simp only [List.map_cons, List.prod_cons]
    exact comp_mul_intertwine (h i (List.mem_cons_self ..))
      (comp_list_prod_intertwine e a b l fun j hj => h j (List.mem_cons_of_mem _ hj))

section Pair

variable {cZ : Z.tensor Z ⟶ Z.tensor Z}
  (hcZ : tensorHom iZ iZ ≫ c = cZ ≫ tensorHom iZ iZ)
include hcZ

/-- A morphism of the last two factors commutes with an inclusion of each of them. -/
theorem shifted_pair_comp {U V : WeightRepresentation RD q} (e : L.tensor U ⟶ V) :
    ((associator L (U.tensor Z) Z).inv ≫
        tensorHom ((associator L U Z).inv ≫ tensorHom e iZ) iZ) ≫
      ((associator V Y Y).hom ≫ tensorHom (𝟙 V) c ≫ (associator V Y Y).inv) =
    tensorHom (𝟙 L) ((associator U Z Z).hom ≫ tensorHom (𝟙 U) cZ ≫ (associator U Z Z).inv) ≫
      ((associator L (U.tensor Z) Z).inv ≫
        tensorHom ((associator L U Z).inv ≫ tensorHom e iZ) iZ) := by
  refine hom_ext (TensorProduct.ext (LinearMap.ext fun a =>
    TensorProduct.ext_threefold fun p x y => ?_))
  have key : (((associator L (U.tensor Z) Z).inv ≫
          tensorHom ((associator L U Z).inv ≫ tensorHom e iZ) iZ).toLinearMap ∘ₗ
        TensorProduct.mk k L.space ((U.space ⊗[k] Z.space) ⊗[k] Z.space) a) ∘ₗ
        (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
          TensorProduct.mk k U.space (Z.space ⊗[k] Z.space) p =
      (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
        TensorProduct.mk k _ (Y.space ⊗[k] Y.space) (e.toLinearMap (a ⊗ₜ p)) ∘ₗ
          (tensorHom iZ iZ).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  have hxy : c.toLinearMap (iZ.toLinearMap x ⊗ₜ[k] iZ.toLinearMap y) =
      (tensorHom iZ iZ).toLinearMap (cZ.toLinearMap (x ⊗ₜ[k] y)) :=
    LinearMap.congr_fun (congrArg Hom.toLinearMap hcZ) (x ⊗ₜ[k] y)
  refine Eq.trans ?_ (LinearMap.congr_fun key (cZ.toLinearMap (x ⊗ₜ[k] y))).symm
  simp only [comp_toLinearMap, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply,
    LinearMap.compr₂ₛₗ_apply]
  rw [← hxy]
  rfl

/-- The inclusion carries morphisms at neighbouring factors of `Z` to those shifted by one. -/
theorem prefixIncl_comp_powerPair : ∀ (n i : ℕ) (h : i + 1 < n),
    prefixIncl iL iZ n ≫ powerPair c (n + 1) (i + 1) (by omega) =
      tensorHom (𝟙 L) (powerPair cZ n i h) ≫ prefixIncl iL iZ n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, h => absurd h (by omega)
  | n + 2, i, h => by
    rcases eq_or_ne i n with rfl | e
    · rw [show powerPair c (i + 2 + 1) (i + 1) (by omega) =
          (associator (Y.tensorPower (i + 1)) Y Y).hom ≫ tensorHom (𝟙 _) c ≫
            (associator (Y.tensorPower (i + 1)) Y Y).inv from dif_pos rfl,
        show powerPair cZ (i + 2) i h = (associator (Z.tensorPower i) Z Z).hom ≫
          tensorHom (𝟙 _) cZ ≫ (associator (Z.tensorPower i) Z Z).inv from dif_pos rfl]
      exact shifted_pair_comp hcZ (prefixIncl iL iZ i)
    · have hi : i + 1 < n + 1 := by omega
      rw [show powerPair c (n + 2 + 1) (i + 1) (by omega) =
          tensorHom (powerPair c (n + 2) (i + 1) (by omega)) (𝟙 Y) from dif_neg (by omega),
        show powerPair cZ (n + 2) i h = tensorHom (powerPair cZ (n + 1) i hi) (𝟙 Z) from dif_neg e]
      have ih := prefixIncl_comp_powerPair (n + 1) i hi
      refine hom_ext (TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext' fun p y => ?_))
      exact congrArg (fun z => z ⊗ₜ[k] iZ.toLinearMap y)
          (congrArg (fun f => f.toLinearMap (a ⊗ₜ p)) ih)

end Pair

section Single

variable {g : Y ⟶ Y} {gZ : Z ⟶ Z} (hg : iZ ≫ g = gZ ≫ iZ)
include hg

/-- The inclusion carries morphisms at single factors of `Z` to those shifted by one. -/
theorem prefixIncl_comp_powerSingle : ∀ (n i : ℕ) (h : i < n),
    prefixIncl iL iZ n ≫ powerSingle g (n + 1) (i + 1) (by omega) =
      tensorHom (𝟙 L) (powerSingle gZ n i h) ≫ prefixIncl iL iZ n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    rcases eq_or_ne i n with rfl | e
    · rw [powerSingle_succ_self, powerSingle_succ_self]
      refine hom_ext (TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext' fun p y => ?_))
      exact congrArg (fun z => (prefixIncl iL iZ i).toLinearMap (a ⊗ₜ p) ⊗ₜ[k] z)
          (congrArg (fun f => f.toLinearMap y) hg)
    · have hi : i < n := by omega
      rw [powerSingle_succ g (show i + 1 < n + 1 by omega), powerSingle_succ gZ hi]
      have ih := prefixIncl_comp_powerSingle n i hi
      refine hom_ext (TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext' fun p y => ?_))
      exact congrArg (fun z => z ⊗ₜ[k] iZ.toLinearMap y)
          (congrArg (fun f => f.toLinearMap (a ⊗ₜ p)) ih)

end Single

/-- An intertwining of morphisms persists with one more factor. -/
theorem comp_tensorAssocHom_intertwine {U V : WeightRepresentation RD q} {e : L.tensor U ⟶ V}
    {B : CategoryTheory.End V} {x : CategoryTheory.End (L.tensor U)} (h : e ≫ B = x ≫ e) :
    ((associator L U Z).inv ≫ tensorHom e iZ) ≫ tensorRightHom Y V B =
      tensorAssocHom L U Z x ≫ (associator L U Z).inv ≫ tensorHom e iZ := by
  refine (?_ : _ = ((associator L U Z).inv ≫ tensorRightHom Z _ x ≫ (associator L U Z).hom) ≫
    (associator L U Z).inv ≫ tensorHom e iZ)
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg ((associator L U Z).inv ≫ ·) (hom_ext (TensorProduct.ext' fun u z =>
    congrArg (· ⊗ₜ[k] iZ.toLinearMap z) (congrArg (fun f => f.toLinearMap u) h)))

section Loop

variable {c₂ : L.tensor Z ⟶ L.tensor Z}
  (hcL : tensorHom iL iZ ≫ c ≫ c = c₂ ≫ tensorHom iL iZ)
include hcL

/-- The double crossing of the first two places preserves the image of the inclusion. -/
theorem exists_comp_pairSeq_sq : ∀ n, ∃ x : CategoryTheory.End (L.tensor (Z.tensorPower n)),
    prefixIncl iL iZ n ≫ (pairSeq c (n + 1) 0 * pairSeq c (n + 1) 0) = x ≫ prefixIncl iL iZ n
  | 0 => ⟨1, by
      rw [show pairSeq c (0 + 1) 0 = 1 from dif_neg (by omega), mul_one]
      exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | 1 => ⟨tensorHom (𝟙 L) (leftUnitor Z).hom ≫ c₂ ≫ tensorHom (𝟙 L) (leftUnitor Z).inv, by
      let s : Y.tensor Y ⟶ ((unit RD q).tensor Y).tensor Y := tensorHom (leftUnitor Y).inv (𝟙 Y)
      let P : ((unit RD q).tensor Y).tensor Y ⟶ ((unit RD q).tensor Y).tensor Y :=
        (associator (unit RD q) Y Y).hom ≫ tensorHom (𝟙 _) c ≫ (associator (unit RD q) Y Y).inv
      have hP : pairSeq c 2 0 = P := (dif_pos (by omega)).trans (dif_pos rfl)
      have hs : s ≫ P = c ≫ s := by
        refine hom_ext (TensorProduct.ext' fun y y' => ?_)
        have key : ∀ z : Y.space ⊗[k] Y.space, s.toLinearMap z =
            (TensorProduct.assoc k k Y.space Y.space).symm ((1 : k) ⊗ₜ[k] z) := fun z =>
          LinearMap.congr_fun (f := s.toLinearMap)
            (g := (TensorProduct.assoc k k Y.space Y.space).symm.toLinearMap ∘ₗ
              TensorProduct.mk k k (Y.space ⊗[k] Y.space) 1) (TensorProduct.ext' fun _ _ => rfl) z
        exact (key (c.toLinearMap (y ⊗ₜ y'))).symm
      have ht : prefixIncl iL iZ 1 = tensorHom (𝟙 L) (leftUnitor Z).hom ≫ tensorHom iL iZ ≫ s := by
        refine hom_ext (TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext' fun r z => ?_))
        show ((1 : k) ⊗ₜ[k] iL.toLinearMap ((show k from r) • a)) ⊗ₜ[k] iZ.toLinearMap z =
          ((1 : k) ⊗ₜ[k] iL.toLinearMap a) ⊗ₜ[k] iZ.toLinearMap ((show k from r) • z)
        rw [map_smul, map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      have hu : tensorHom (𝟙 L) (leftUnitor Z).inv ≫ tensorHom (𝟙 L) (leftUnitor Z).hom = 𝟙 _ :=
        hom_ext (TensorProduct.ext' fun a z => congrArg (a ⊗ₜ[k] ·)
          (congrArg (fun f => f.toLinearMap z) (leftUnitor Z).inv_hom_id))
      have main : (tensorHom (𝟙 L) (leftUnitor Z).hom ≫ tensorHom iL iZ ≫ s) ≫ P ≫ P =
          (tensorHom (𝟙 L) (leftUnitor Z).hom ≫ c₂ ≫ tensorHom (𝟙 L) (leftUnitor Z).inv) ≫
            tensorHom (𝟙 L) (leftUnitor Z).hom ≫ tensorHom iL iZ ≫ s := by
        simp only [Category.assoc, reassoc_of% hs, hs, reassoc_of% hcL, reassoc_of% hu]
      refine (?_ : prefixIncl iL iZ 1 ≫ pairSeq c 2 0 ≫ pairSeq c 2 0 =
        (tensorHom (𝟙 L) (leftUnitor Z).hom ≫ c₂ ≫ tensorHom (𝟙 L) (leftUnitor Z).inv) ≫
          prefixIncl iL iZ 1)
      rw [ht, hP]
      exact main⟩
  | n + 2 => by
    obtain ⟨x, hx⟩ := exists_comp_pairSeq_sq (n + 1)
    exact ⟨tensorAssocHom L _ Z x, (congrArg (prefixIncl iL iZ (n + 2) ≫ ·)
      (pairSeq_sq_succ c (by omega))).trans (comp_tensorAssocHom_intertwine hx)⟩

variable (hL : iL ≫ pL = 𝟙 L) (hZ : iZ ≫ pZ = 𝟙 Z)
include hL hZ

/-- The inclusion carries the loop to the double crossing of the first two places. -/
theorem prefixIncl_comp_pairSeq_sq (n : ℕ) :
    prefixIncl iL iZ n ≫ (pairSeq c (n + 1) 0 * pairSeq c (n + 1) 0) =
      prefixLoop iL iZ pL pZ c n ≫ prefixIncl iL iZ n := by
  obtain ⟨x, hx⟩ := exists_comp_pairSeq_sq hcL n
  rw [prefixLoop, reassoc_of% hx, prefixIncl_comp_prefixRet hL hZ, Category.comp_id, hx]

omit hcL hL in
/-- A further factor does not change the loop. -/
theorem prefixLoop_succ {n : ℕ} (hn : 0 < n) :
    prefixLoop iL iZ pL pZ c (n + 1) =
      tensorAssocHom L _ Z (prefixLoop iL iZ pL pZ c n) := by
  rw [prefixLoop, pairSeq_sq_succ c (show 0 + 1 < n + 1 by omega)]
  refine (?_ : ((associator L (Z.tensorPower n) Z).inv ≫ tensorHom (prefixIncl iL iZ n) iZ) ≫
      tensorRightHom Y (Y.tensorPower (n + 1)) (pairSeq c (n + 1) 0 * pairSeq c (n + 1) 0) ≫
      tensorHom (prefixRet pL pZ n) pZ ≫ (associator L (Z.tensorPower n) Z).hom =
    (associator L (Z.tensorPower n) Z).inv ≫ tensorRightHom Z _ (prefixLoop iL iZ pL pZ c n) ≫
      (associator L (Z.tensorPower n) Z).hom)
  generalize hB : pairSeq c (n + 1) 0 * pairSeq c (n + 1) 0 = B
  have e : tensorHom (prefixIncl iL iZ n) iZ ≫ tensorRightHom Y _ B ≫
      tensorHom (prefixRet pL pZ n) pZ =
        tensorRightHom Z _ (prefixIncl iL iZ n ≫ B ≫ prefixRet pL pZ n) :=
    hom_ext (TensorProduct.ext' fun a b => congrArg
      ((prefixRet pL pZ n).toLinearMap (B.toLinearMap ((prefixIncl iL iZ n).toLinearMap a)) ⊗ₜ[k] ·)
      (congrArg (fun f => f.toLinearMap b) hZ))
  rw [prefixLoop, hB, Category.assoc, reassoc_of% e]

end Loop

section Twist

variable {c₂ : L.tensor Z ⟶ L.tensor Z} {cZ : Z.tensor Z ⟶ Z.tensor Z}
  (hcL : tensorHom iL iZ ≫ c ≫ c = c₂ ≫ tensorHom iL iZ)
  (hcZ : tensorHom iZ iZ ≫ c = cZ ≫ tensorHom iZ iZ) (hL : iL ≫ pL = 𝟙 L) (hZ : iZ ≫ pZ = 𝟙 Z)
include hcL hcZ hL hZ

/-- The inclusion carries the loops round `L` to the full twist of the first places. -/
theorem prefixIncl_comp_prefixTwist {n m : ℕ} (h : m ≤ n) :
    prefixIncl iL iZ n ≫ prefixTwist c (n + 1) (m + 1) =
      (fullLoop (prefixLoop iL iZ pL pZ c n)
        (fun i => tensorLeftHom L _ (pairSeq cZ n i)) m :
          CategoryTheory.End (L.tensor (Z.tensorPower n))) ≫ prefixIncl iL iZ n := by
  rw [prefixTwist, prod_doubleCrossing_eq_fullLoop, fullLoop, fullLoop]
  refine comp_list_prod_intertwine _ _ _ _ fun i hi => ?_
  rw [List.mem_range] at hi
  induction i with
  | zero => exact prefixIncl_comp_pairSeq_sq hcL hL hZ n
  | succ i ih =>
    have hp : prefixIncl iL iZ n ≫ pairSeq c (n + 1) (i + 1) =
        tensorLeftHom L _ (pairSeq cZ n i) ≫ prefixIncl iL iZ n := by
      rw [pairSeq, pairSeq, dif_pos (by omega), dif_pos (by omega)]
      exact prefixIncl_comp_powerPair hcZ n i (by omega)
    rw [loopCrossing_succ, loopCrossing_succ]
    exact comp_mul_intertwine (comp_mul_intertwine hp (ih (by omega))) hp

end Twist

end Letters

end WeightRepresentation

end Canon
