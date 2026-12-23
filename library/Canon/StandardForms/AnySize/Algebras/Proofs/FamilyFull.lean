import Canon.StandardForms.AnySize.Algebras.Proofs.LabelInduction
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Maps of families are given on single labels

A map of families is determined by its components at single labels, and every tuple of maps of
the chains at single labels extends: the product along a partition is a tensor product over `k`
and the value at the empty set is free on its generator.

## Main definitions and results

* `StandardForms.AnySize.Algebras.Family.prodHom`: the map on a union given by maps on the summands.
* `StandardForms.AnySize.Algebras.Family.singles`: the chains at single labels, a fully faithful
  functor.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open Labels

variable {k : Type u} [Field k]

namespace Family

variable {m p : ℕ} {F G : Family k m p} {S T U : Labels m}

/-- An element over a union is a sum of products. -/
theorem mul_induction (h : IsPartition S T U) {i j} (hij : i ≤ j)
    {motive : (F.chain U).car i j hij → Prop} (z : (F.chain U).car i j hij) (zero : motive 0)
    (mul : ∀ x y, motive (F.mul h hij x y)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive z := by
  obtain ⟨w, rfl⟩ := (F.bijective h hij).2 z
  induction w using TensorProduct.induction_on with
  | zero => simpa using zero
  | tmul x y => simpa using mul x y
  | add x y hx hy => simpa using add _ _ hx hy

/-- Maps of chains on a union that agree on products are equal. -/
theorem hom_ext_of_mul (h : IsPartition S T U) {D : Chain k p} {f g : F.chain U ⟶ D}
    (e : ∀ {i j} (hij : i ≤ j) x y,
      Chain.Hom.app f hij (F.mul h hij x y) = Chain.Hom.app g hij (F.mul h hij x y)) : f = g :=
  Chain.hom_ext fun _ _ hij z => by
    induction z using mul_induction h hij with
    | zero => simp
    | mul x y => exact e hij x y
    | add x y hx hy => simp only [map_add, hx, hy]

/-- An element over the empty set is a multiple of the generator. -/
theorem exists_smul_gen (F : Family k m p) {i j} (hij : i ≤ j)
    (z : (F.chain (empty m)).car i j hij) : ∃ c : k, c • F.gen hij = z :=
  (F.gen_bijective hij).2 z

/-- Maps of chains on the empty set that agree on generators are equal. -/
theorem hom_ext_empty {D : Chain k p} {f g : F.chain (empty m) ⟶ D}
    (e : ∀ {i j} (hij : i ≤ j),
      Chain.Hom.app f hij (F.gen hij) = Chain.Hom.app g hij (F.gen hij)) : f = g :=
  Chain.hom_ext fun _ _ hij z => by
    obtain ⟨c, rfl⟩ := F.exists_smul_gen hij z
    simp only [map_smul, e]

/-- The scalars as the value of a family at the empty set. -/
def genEquiv (F : Family k m p) {i j : Fin (p + 1)} (hij : i ≤ j) :
    k ≃ₗ[k] (F.chain (empty m)).car i j hij :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (F.gen hij)) (F.gen_bijective hij)

/-- A scalar goes to that multiple of the generator. -/
theorem genEquiv_apply (F : Family k m p) {i j : Fin (p + 1)} (hij : i ≤ j) (c : k) :
    F.genEquiv hij c = c • F.gen hij := rfl

/-- The map of the values at the empty set that keeps the generators. -/
def emptyHom (F G : Family k m p) : F.chain (empty m) ⟶ G.chain (empty m) where
  app hij := ((F.genEquiv hij).symm.trans (G.genEquiv hij)).toLinearMap
  map_one i := by
    have e : F.genEquiv le_rfl 1 = (F.chain (empty m)).one i := by
      rw [genEquiv_apply, one_smul, F.gen_self]
    rw [← e]
    simp only [LinearEquiv.trans_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [genEquiv_apply, one_smul, G.gen_self]
  map_comp {i j l} hij hjl x y := by
    obtain ⟨a, rfl⟩ := (F.genEquiv hij).surjective x
    obtain ⟨b, rfl⟩ := (F.genEquiv hjl).surjective y
    have e : ∀ H : Family k m p, (H.chain (empty m)).comp hij hjl (H.genEquiv hij a)
        (H.genEquiv hjl b) = H.genEquiv (hij.trans hjl) (b * a) := fun H => by
      simp [genEquiv_apply, H.comp_gen, smul_smul]
    simp [e]
  bijective i := LinearEquiv.bijective _

/-- The map at the empty set keeps the generators. -/
theorem emptyHom_gen {i j : Fin (p + 1)} (hij : i ≤ j) :
    Chain.Hom.app (emptyHom F G) hij (F.gen hij) = G.gen hij := by
  have e : ∀ H : Family k m p, H.genEquiv hij 1 = H.gen hij := fun H => one_smul k _
  rw [← e F, ← e G]
  simp [emptyHom]

/-- The product of a partition as a linear equivalence. -/
def mulEquiv (F : Family k m p) (h : IsPartition S T U) {i j : Fin (p + 1)} (hij : i ≤ j) :
    (F.chain S).car i j hij ⊗[k] (F.chain T).car i j hij ≃ₗ[k] (F.chain U).car i j hij :=
  LinearEquiv.ofBijective (TensorProduct.lift (F.mul h hij)) (F.bijective h hij)

/-- The map on a union given by maps on the summands. -/
def prodHom (h : IsPartition S T U) (φ : F.chain S ⟶ G.chain S) (ψ : F.chain T ⟶ G.chain T) :
    F.chain U ⟶ G.chain U where
  app hij := (G.mulEquiv h hij).toLinearMap ∘ₗ
    TensorProduct.map (Chain.Hom.app φ hij) (Chain.Hom.app ψ hij) ∘ₗ
      (F.mulEquiv h hij).symm.toLinearMap
  map_one i := by
    have e : (F.mulEquiv h le_rfl).symm ((F.chain U).one i) =
        (F.chain S).one i ⊗ₜ[k] (F.chain T).one i :=
      (LinearEquiv.symm_apply_eq _).2 (F.mul_one h i).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, map_tmul, φ.map_one, ψ.map_one]
    exact G.mul_one h i
  map_comp {i j l} hij hjl z w := by
    have e : ∀ {a b} (hab : a ≤ b) x y, (F.mulEquiv h hab).symm (F.mul h hab x y) = x ⊗ₜ[k] y :=
      fun hab x y => (LinearEquiv.symm_apply_eq _).2 rfl
    induction z using mul_induction h hij with
    | zero => simp
    | mul x y =>
      induction w using mul_induction h hjl with
      | zero => simp
      | mul x' y' =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, F.interchange, e, map_tmul,
          φ.map_comp, ψ.map_comp]
        exact (G.interchange h hij hjl _ _ _ _).symm
      | add u v hu hv => simp only [map_add, hu, hv]
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  bijective i :=
    (G.mulEquiv h le_rfl).bijective.comp
      ((TensorProduct.congr (LinearEquiv.ofBijective _ (φ.bijective i))
        (LinearEquiv.ofBijective _ (ψ.bijective i))).bijective.comp
          (F.mulEquiv h le_rfl).symm.bijective)

/-- The map on a union takes a product to the product of the values. -/
theorem prodHom_mul (h : IsPartition S T U) (φ : F.chain S ⟶ G.chain S)
    (ψ : F.chain T ⟶ G.chain T) {i j} (hij : i ≤ j) (x : (F.chain S).car i j hij)
    (y : (F.chain T).car i j hij) :
    Chain.Hom.app (prodHom h φ ψ) hij (F.mul h hij x y) =
      G.mul h hij (Chain.Hom.app φ hij x) (Chain.Hom.app ψ hij y) := by
  have e : (F.mulEquiv h hij).symm (F.mul h hij x y) = x ⊗ₜ[k] y :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  simp only [prodHom, LinearMap.comp_apply, LinearEquiv.coe_coe, e, map_tmul]
  rfl

/-- Tensoring with the map of the empty set does nothing. -/
theorem prodHom_empty (h : IsPartition S T S) (hT : T = empty m) (φ : F.chain S ⟶ G.chain S)
    (ψ : F.chain T ⟶ G.chain T) (hψ : ∀ {i j} (hij : i ≤ j) (e : empty m = T),
      Chain.Hom.app ψ hij (e ▸ F.gen hij) = e ▸ G.gen hij) : prodHom h φ ψ = φ := by
  subst hT
  refine hom_ext_of_mul h fun {i j} hij x y => ?_
  obtain ⟨c, rfl⟩ := F.exists_smul_gen hij y
  rw [prodHom_mul, map_smul, map_smul, map_smul, hψ hij rfl]
  simp only [G.mul_gen, F.mul_gen, map_smul]

/-- Maps of families that agree at single labels are equal. -/
theorem hom_ext_single {f g : F ⟶ G}
    (e : ∀ β, Hom.app f (single β) = Hom.app g (single β)) : f = g := by
  suffices ∀ n ≤ m, ∀ S, Below n S → Hom.app f S = Hom.app g S from
    hom_ext fun S => this m le_rfl S (below_self S)
  intro n
  induction n with
  | zero =>
    intro _ S hS
    rw [eq_empty_of_below_zero hS]
    exact hom_ext_empty fun hij => (f.map_gen hij).trans (g.map_gen hij).symm
  | succ n ih =>
    intro hn S hS
    by_cases ht : S.1 (⟨n, hn⟩ : Fin m).succ
    · refine hom_ext_of_mul (isPartition_erase ht) fun hij x y => ?_
      rw [f.map_mul, g.map_mul, e, ih (Nat.le_of_succ_le hn) _ hS.erase]
    · exact ih (Nat.le_of_succ_le hn) S (hS.of_not_mem ht)

/-- Maps on the sets bounded by `n` that respect products, extended by a map at the label `n + 1`,
respect a product whose first factor contains that label. -/
theorem prodHom_erase_mul {n : ℕ} {hn : n < m}
    (φ : F.chain (single (⟨n, hn⟩ : Fin m)) ⟶ G.chain (single (⟨n, hn⟩ : Fin m)))
    (app : ∀ S, Below n S → (F.chain S ⟶ G.chain S))
    (hmul : ∀ {S T U} (h : IsPartition S T U) (hU : Below n U) {i j} (hij : i ≤ j) x y,
      Chain.Hom.app (app U hU) hij (F.mul h hij x y) =
        G.mul h hij (Chain.Hom.app (app S (hU.left h)) hij x)
          (Chain.Hom.app (app T (hU.right h)) hij y))
    (h : IsPartition S T U) (hU : Below (n + 1) U) (hS : S.1 (⟨n, hn⟩ : Fin m).succ)
    (hT : ¬ T.1 (⟨n, hn⟩ : Fin m).succ) {i j : Fin (p + 1)} (hij : i ≤ j)
    (x : (F.chain S).car i j hij) (y : (F.chain T).car i j hij) :
    Chain.Hom.app (prodHom (isPartition_erase ((h.2 _).2 (Or.inl hS))) φ (app _ hU.erase)) hij
        (F.mul h hij x y) =
      G.mul h hij
        (Chain.Hom.app (prodHom (isPartition_erase hS) φ (app _ (hU.left h).erase)) hij x)
        (Chain.Hom.app (app T ((hU.right h).of_not_mem hT)) hij y) := by
  induction x using mul_induction (isPartition_erase hS) hij with
  | zero => simp
  | mul a s =>
    rw [F.mul_assoc (isPartition_erase hS) (h.erase_left hS) h
      (isPartition_erase ((h.2 _).2 (Or.inl hS))), prodHom_mul, prodHom_mul, hmul,
      G.mul_assoc (isPartition_erase hS) (h.erase_left hS) h
        (isPartition_erase ((h.2 _).2 (Or.inl hS)))]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

/-- A tuple of maps at single labels extends to the sets of labels bounded by `n`, compatibly
with products and generators. -/
theorem exists_partialHom (φ : ∀ β, F.chain (single β) ⟶ G.chain (single β)) (n : ℕ)
    (hn : n ≤ m) :
    ∃ app : ∀ S, Below n S → (F.chain S ⟶ G.chain S),
      (∀ {S T U} (h : IsPartition S T U) (hU : Below n U) {i j} (hij : i ≤ j) x y,
        Chain.Hom.app (app U hU) hij (F.mul h hij x y) =
          G.mul h hij (Chain.Hom.app (app S (hU.left h)) hij x)
            (Chain.Hom.app (app T (hU.right h)) hij y)) ∧
      (∀ {i j} (hij : i ≤ j) (h : Below n (empty m)),
        Chain.Hom.app (app (empty m) h) hij (F.gen hij) = G.gen hij) ∧
      ∀ β (h : Below n (single β)), app (single β) h = φ β := by
  induction n with
  | zero =>
    refine ⟨fun S hS => eqToHom (by rw [eq_empty_of_below_zero hS]) ≫ emptyHom F G ≫
      eqToHom (by rw [eq_empty_of_below_zero hS]), ?_, ?_, ?_⟩
    · intro S T U h hU i j hij x y
      obtain rfl := eq_empty_of_below_zero hU
      obtain rfl := eq_empty_of_below_zero (hU.left h)
      obtain rfl := eq_empty_of_below_zero (hU.right h)
      obtain ⟨a, rfl⟩ := F.exists_smul_gen hij x
      obtain ⟨b, rfl⟩ := F.exists_smul_gen hij y
      simp [F.mul_gen, G.mul_gen, emptyHom_gen]
    · intro i j hij h
      simp [emptyHom_gen]
    · intro β h
      simpa using h β.succ rfl
  | succ n ih =>
    obtain ⟨app, hmul, hgen, hsingle⟩ := ih (Nat.le_of_succ_le hn)
    let t : Fin m := ⟨n, hn⟩
    classical
    refine ⟨fun S hS => if ht : S.1 t.succ then
      prodHom (isPartition_erase ht) (φ t) (app _ hS.erase) else app S (hS.of_not_mem ht),
      ?_, ?_, ?_⟩
    · intro S T U h hU i j hij x y
      by_cases hS : S.1 t.succ
      · have hT : ¬ T.1 t.succ := fun hT => h.1 _ ⟨hS, hT⟩
        simp only [dif_pos ((h.2 t.succ).2 (Or.inl hS)), dif_pos hS, dif_neg hT]
        exact prodHom_erase_mul (φ t) app hmul h hU hS hT hij x y
      · by_cases hT : T.1 t.succ
        · simp only [dif_pos ((h.2 t.succ).2 (Or.inr hT)), dif_pos hT, dif_neg hS]
          rw [F.mul_comm h, G.mul_comm h]
          exact prodHom_erase_mul (φ t) app hmul h.symm hU hT hS hij y x
        · have hU' : ¬ U.1 t.succ := fun e => ((h.2 _).1 e).elim hS hT
          simp only [dif_neg hU', dif_neg hS, dif_neg hT]
          exact hmul h (hU.of_not_mem hU') hij x y
    · intro i j hij h
      simp only [dif_neg (show ¬ (empty m).1 t.succ from id)]
      exact hgen hij _
    · intro β h
      by_cases ht : (single β).1 t.succ
      · obtain rfl : t = β := Fin.succ_injective _ ht
        simp only [dif_pos ht]
        have hE : ∀ (E : Labels m) (hb : Below n E) (e : empty m = E) {i j} (hij : i ≤ j),
            Chain.Hom.app (app E hb) hij (e ▸ F.gen hij) = e ▸ G.gen hij := by
          rintro E hb rfl i j hij
          exact hgen hij hb
        exact prodHom_empty _ (erase_single t) _ _ fun hij e => hE _ _ e hij
      · simp only [dif_neg ht]
        exact hsingle β _

/-- A tuple of maps of the chains at single labels is that of a map of families. -/
theorem exists_hom (φ : ∀ β, F.chain (single β) ⟶ G.chain (single β)) :
    ∃ f : F ⟶ G, ∀ β, Hom.app f (single β) = φ β := by
  obtain ⟨app, hmul, hgen, hsingle⟩ := exists_partialHom φ m le_rfl
  exact ⟨{ app := fun S => app S (below_self S)
           map_mul := fun h _ _ hij x y => hmul h _ hij x y
           map_gen := fun hij => hgen hij _ }, fun β => hsingle β _⟩

variable (k) in
/-- The chain at a set of labels, as a functor. -/
def evalAt (S : Labels m) : Family k m p ⥤ Chain k p where
  obj F := F.chain S
  map f := Hom.app f S

variable (k) in
/-- The chains at single labels. -/
def singles (m p : ℕ) : Family k m p ⥤ (Fin m → Chain k p) :=
  Functor.pi' fun β => evalAt k (single β)

instance (m p : ℕ) : (singles k m p).Faithful where
  map_injective h := hom_ext_single fun β => congrFun h β

instance (m p : ℕ) : (singles k m p).Full where
  map_surjective φ := (exists_hom φ).imp fun _ h => funext h

end Family

end StandardForms.AnySize.Algebras
