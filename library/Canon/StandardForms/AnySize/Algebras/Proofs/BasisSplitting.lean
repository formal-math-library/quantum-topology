import Canon.StandardForms.AnySize.Algebras.Proofs.BimoduleSplitting
import Canon.StandardForms.AnySize.Algebras.Proofs.FamilyFull
import Canon.StandardForms.AnySize.Algebras.Proofs.Vertex

/-!
# Dual bases and splittings inside chains

In a chain a carrier can have a finite dual basis over the algebra at either end that commutes
with maps of a ring to both ends, and it can be split as a bimodule over rings that map to the
two ends.  Whiskering a dual basis by a constant edge of a family gives such a compatible one;
two compatible bases around a split algebra give a split composite; and if a split carrier times
a projective one is the algebra itself, that algebra is separable.

## Main definitions and results

* `StandardForms.AnySize.Algebras.Chain.HasRightBasis`, `HasLeftBasis`, `Chain.SplitBy`.
* `StandardForms.AnySize.Algebras.Family.hasRightBasis_mul`, `hasLeftBasis_mul`.
* `StandardForms.AnySize.Algebras.Family.nonempty_splitBy`: the algebra of a union of three sets.
* `StandardForms.AnySize.Algebras.Chain.nonempty_splitBy_trans`
* `StandardForms.AnySize.Algebras.Chain.isSeparableAlgebra_of_composite`
-/

universe u

open CategoryTheory Simplicial
open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

variable {k : Type u} [Field k]

namespace Chain

variable {p : ℕ} (C : Chain k p)

section Bases

variable {R : Type u} [AddCommGroup R] [Module k R] {i j : Fin (p + 1)}

/-- A finite dual basis of a carrier over the algebra on its right that commutes with `R`, mapped
to the two algebras. -/
def HasRightBasis (hij : i ≤ j) (u : R →ₗ[k] C.car i i le_rfl) (v : R →ₗ[k] C.car j j le_rfl) :
    Prop :=
  ∃ (n : ℕ) (y : Fin n → C.car i j hij) (g : Fin n → (C.car i j hij →ₗ[k] C.car j j le_rfl)),
    (∀ s m b, g s (C.comp hij le_rfl m b) = C.comp le_rfl le_rfl (g s m) b) ∧
    (∀ s a m, g s (C.comp le_rfl hij (u a) m) = C.comp le_rfl le_rfl (v a) (g s m)) ∧
    (∀ s a, C.comp le_rfl hij (u a) (y s) = C.comp hij le_rfl (y s) (v a)) ∧
    ∀ m, ∑ s, C.comp hij le_rfl (y s) (g s m) = m

/-- A finite dual basis of a carrier over the algebra on its left that commutes with `R`, mapped
to the two algebras. -/
def HasLeftBasis (hij : i ≤ j) (u : R →ₗ[k] C.car i i le_rfl) (v : R →ₗ[k] C.car j j le_rfl) :
    Prop :=
  ∃ (n : ℕ) (x : Fin n → C.car i j hij) (f : Fin n → (C.car i j hij →ₗ[k] C.car i i le_rfl)),
    (∀ s b m, f s (C.comp le_rfl hij b m) = C.comp le_rfl le_rfl b (f s m)) ∧
    (∀ s m a, f s (C.comp hij le_rfl m (v a)) = C.comp le_rfl le_rfl (f s m) (u a)) ∧
    (∀ s a, C.comp le_rfl hij (u a) (x s) = C.comp hij le_rfl (x s) (v a)) ∧
    ∀ m, ∑ s, C.comp le_rfl hij (f s m) (x s) = m

variable {C} {D : Chain k p} (φ : C ≅ D)

/-- An isomorphism of chains and its inverse cancel on the carriers. -/
theorem hom_app_inv_app (hij : i ≤ j) (x : D.car i j hij) :
    Hom.app φ.hom hij (Hom.app φ.inv hij x) = x :=
  congrArg (fun f => Hom.app f hij x) φ.inv_hom_id

/-- An isomorphism of chains and its inverse cancel on the carriers, in the other order. -/
theorem inv_app_hom_app (hij : i ≤ j) (x : C.car i j hij) :
    Hom.app φ.inv hij (Hom.app φ.hom hij x) = x :=
  congrArg (fun f => Hom.app f hij x) φ.hom_inv_id

/-- Compatible right bases pass along isomorphisms of chains. -/
theorem HasRightBasis.congr {hij : i ≤ j} {u : R →ₗ[k] C.car i i le_rfl}
    {v : R →ₗ[k] C.car j j le_rfl} (h : C.HasRightBasis hij u v)
    {u' : R →ₗ[k] D.car i i le_rfl} {v' : R →ₗ[k] D.car j j le_rfl}
    (hu : ∀ a, Hom.app φ.hom le_rfl (u a) = u' a) (hv : ∀ a, Hom.app φ.hom le_rfl (v a) = v' a) :
    D.HasRightBasis hij u' v' := by
  obtain ⟨n, y, g, hg, hg', hy, hs⟩ := h
  refine ⟨n, fun s => Hom.app φ.hom hij (y s),
    fun s => Hom.app φ.hom le_rfl ∘ₗ g s ∘ₗ Hom.app φ.inv hij, fun s m b => ?_, fun s a m => ?_,
    fun s a => ?_, fun m => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [φ.inv.map_comp hij le_rfl, hg, φ.hom.map_comp le_rfl le_rfl, hom_app_inv_app]
  · simp only [LinearMap.comp_apply]
    rw [φ.inv.map_comp le_rfl hij, ← hu, inv_app_hom_app, hg', φ.hom.map_comp le_rfl le_rfl, hv]
  · rw [← hu, ← φ.hom.map_comp le_rfl hij, hy, φ.hom.map_comp hij le_rfl, hv]
  · conv_rhs => rw [← hom_app_inv_app φ hij m, ← hs (Hom.app φ.inv hij m), map_sum]
    exact Finset.sum_congr rfl fun s _ => (φ.hom.map_comp hij le_rfl _ _).symm

/-- Compatible left bases pass along isomorphisms of chains. -/
theorem HasLeftBasis.congr {hij : i ≤ j} {u : R →ₗ[k] C.car i i le_rfl}
    {v : R →ₗ[k] C.car j j le_rfl} (h : C.HasLeftBasis hij u v)
    {u' : R →ₗ[k] D.car i i le_rfl} {v' : R →ₗ[k] D.car j j le_rfl}
    (hu : ∀ a, Hom.app φ.hom le_rfl (u a) = u' a) (hv : ∀ a, Hom.app φ.hom le_rfl (v a) = v' a) :
    D.HasLeftBasis hij u' v' := by
  obtain ⟨n, x, f, hf, hf', hx, hs⟩ := h
  refine ⟨n, fun s => Hom.app φ.hom hij (x s),
    fun s => Hom.app φ.hom le_rfl ∘ₗ f s ∘ₗ Hom.app φ.inv hij, fun s b m => ?_, fun s m a => ?_,
    fun s a => ?_, fun m => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [φ.inv.map_comp le_rfl hij, hf, φ.hom.map_comp le_rfl le_rfl, hom_app_inv_app]
  · simp only [LinearMap.comp_apply]
    rw [φ.inv.map_comp hij le_rfl, ← hv, inv_app_hom_app, hf', φ.hom.map_comp le_rfl le_rfl, hu]
  · rw [← hu, ← φ.hom.map_comp le_rfl hij, hx, φ.hom.map_comp hij le_rfl, hv]
  · conv_rhs => rw [← hom_app_inv_app φ hij m, ← hs (Hom.app φ.inv hij m), map_sum]
    exact Finset.sum_congr rfl fun s _ => (φ.hom.map_comp le_rfl hij _ _).symm

end Bases

variable {R R' : Type u} [Ring R] [Algebra k R] [Ring R'] [Algebra k R']

/-- A carrier is split as a bimodule over rings mapped to the two algebras. -/
abbrev SplitBy {i j : Fin (p + 1)} (hij : i ≤ j) (u : R →ₗ[k] C.car i i le_rfl)
    (w : R' →ₗ[k] C.car j j le_rfl) :=
  BimoduleSplitting (X := C.car i j hij) (R := R) (R' := R') ((C.comp le_rfl hij) ∘ₗ u)
    ((C.comp hij le_rfl).compl₂ w)

variable {C}

/-- Splittings pass along isomorphisms of chains. -/
theorem nonempty_splitBy_congr {D : Chain k p} (φ : C ≅ D) {i j : Fin (p + 1)} {hij : i ≤ j}
    {u : R →ₗ[k] C.car i i le_rfl} {w : R' →ₗ[k] C.car j j le_rfl}
    (h : Nonempty (C.SplitBy hij u w)) {u' : R →ₗ[k] D.car i i le_rfl}
    {w' : R' →ₗ[k] D.car j j le_rfl} (hu : ∀ a, Hom.app φ.hom le_rfl (u a) = u' a)
    (hw : ∀ a, Hom.app φ.hom le_rfl (w a) = w' a) : Nonempty (D.SplitBy hij u' w') := by
  obtain ⟨P⟩ := h
  refine ⟨P.retract (n := 1) (fun _ => Hom.app φ.inv hij) (fun _ => Hom.app φ.hom hij)
    (fun _ a z => ?_) (fun _ b z => ?_) (fun _ a x => ?_) (fun _ b x => ?_) fun z => ?_⟩
  · change Hom.app φ.inv hij (D.comp le_rfl hij (u' a) z) = _
    rw [φ.inv.map_comp le_rfl hij, ← hu, inv_app_hom_app]
    rfl
  · change Hom.app φ.inv hij (D.comp hij le_rfl z (w' b)) = _
    rw [φ.inv.map_comp hij le_rfl, ← hw, inv_app_hom_app]
    rfl
  · change Hom.app φ.hom hij (C.comp le_rfl hij (u a) x) = D.comp le_rfl hij (u' a) _
    rw [φ.hom.map_comp le_rfl hij, hu]
  · change Hom.app φ.hom hij (C.comp hij le_rfl x (w b)) = D.comp hij le_rfl _ (w' b)
    rw [φ.hom.map_comp hij le_rfl, hw]
  · simp [hom_app_inv_app]

variable (C) {i j l : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l)

/-- Compatible bases on both sides of a split algebra make the composite split. -/
theorem nonempty_splitBy_trans {u : R →ₗ[k] C.car i i le_rfl} {v : R →ₗ[k] C.car j j le_rfl}
    {v' : R' →ₗ[k] C.car j j le_rfl} {w : R' →ₗ[k] C.car l l le_rfl}
    (hP : C.HasRightBasis hij u v) (hQ : C.HasLeftBasis hjl v' w)
    (hS : Nonempty (C.SplitBy (le_refl j) v v')) :
    Nonempty (C.SplitBy (hij.trans hjl) u w) := by
  obtain ⟨S⟩ := hS
  obtain ⟨m, x, f, hf, hf', hx, hfx⟩ := hQ
  obtain ⟨n, y, g, hg, hg', hy, hgy⟩ := hP
  -- the second carrier is a retract of a power of the algebra
  let Q : C.SplitBy hjl v w :=
    S.retract f (fun s => (C.comp le_rfl hjl).flip (x s))
      (fun s a q => hf s (v a) q) (fun s b q => hf' s q b)
      (fun s a b => C.assoc le_rfl le_rfl hjl (v a) b (x s))
      (fun s b c => by
        change C.comp le_rfl hjl (C.comp le_rfl le_rfl c (v' b)) (x s) =
          C.comp hjl le_rfl (C.comp le_rfl hjl c (x s)) (w b)
        rw [C.assoc le_rfl le_rfl hjl, hx, ← C.assoc le_rfl hjl le_rfl])
      hfx
  have hbal : ∀ s m b q, C.comp le_rfl hjl (g s (C.comp hij le_rfl m b)) q =
      C.comp le_rfl hjl (g s m) (C.comp le_rfl hjl b q) := fun s m b q => by
    rw [hg, C.assoc le_rfl le_rfl hjl]
  -- and the composite of a power of the second carrier
  refine ⟨Q.retract (fun s => (C.balanced hij hjl).lift (Z := C.car j l hjl)
      ((C.comp le_rfl hjl) ∘ₗ g s) (hbal s))
    (fun s => C.comp hij hjl (y s)) (fun s a z => ?_) (fun s b z => ?_) (fun s a q => ?_)
    (fun s b q => (C.assoc hij hjl le_rfl (y s) q (w b)).symm) fun z => ?_⟩
  · induction z using (C.balanced hij hjl).induction_on with
    | zero => simp
    | tmul p q =>
      change (C.balanced hij hjl).lift _ _
          (C.comp le_rfl (hij.trans hjl) (u a) (C.comp hij hjl p q)) =
        C.comp le_rfl hjl (v a) ((C.balanced hij hjl).lift _ _ (C.comp hij hjl p q))
      rw [← C.assoc le_rfl hij hjl, IsBalanced.lift_apply, IsBalanced.lift_apply]
      simp only [LinearMap.comp_apply]
      rw [hg', C.assoc le_rfl le_rfl hjl]
    | add z z' h h' => simp only [map_add, h, h']
  · induction z using (C.balanced hij hjl).induction_on with
    | zero => simp
    | tmul p q =>
      change (C.balanced hij hjl).lift _ _
          (C.comp (hij.trans hjl) le_rfl (C.comp hij hjl p q) (w b)) =
        C.comp hjl le_rfl ((C.balanced hij hjl).lift _ _ (C.comp hij hjl p q)) (w b)
      rw [C.assoc hij hjl le_rfl, IsBalanced.lift_apply, IsBalanced.lift_apply]
      simp only [LinearMap.comp_apply]
      rw [← C.assoc le_rfl hjl le_rfl]
    | add z z' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  · change C.comp hij hjl (y s) (C.comp le_rfl hjl (v a) q) =
      C.comp le_rfl (hij.trans hjl) (u a) (C.comp hij hjl (y s) q)
    rw [← C.assoc hij le_rfl hjl, ← hy, C.assoc le_rfl hij hjl]
  · induction z using (C.balanced hij hjl).induction_on with
    | zero => simp
    | tmul p q =>
      simp only [IsBalanced.lift_apply, LinearMap.comp_apply]
      rw [Finset.sum_congr rfl fun s _ => (C.assoc hij le_rfl hjl (y s) (g s p) q).symm,
        ← LinearMap.sum_apply, ← map_sum, hgy]
    | add z z' h h' => simp only [map_add, Finset.sum_add_distrib, h, h']

/-- If a split carrier composed with one that is projective on the right is the algebra, with
that algebra on the outside, then the algebra is separable. -/
theorem isSeparableAlgebra_of_composite (u : R →ₗ[k] C.car i i le_rfl)
    (v : R' ≃ₐ[k] (C.vertexAlg j).carrier) (w : R ≃ₐ[k] (C.vertexAlg l).carrier)
    (hP : Nonempty (C.SplitBy hij u v.toLinearMap))
    (hU : ∃ (n : ℕ) (y : Fin n → C.car j l hjl)
      (g : Fin n → (C.car j l hjl →ₗ[k] C.car l l le_rfl)),
      (∀ s m b, g s (C.comp hjl le_rfl m b) = C.comp le_rfl le_rfl (g s m) b) ∧
        ∀ m, ∑ s, C.comp hjl le_rfl (y s) (g s m) = m)
    (Φ : R ≃ₗ[k] C.car i l (hij.trans hjl))
    (hl : ∀ a b, Φ (a * b) = C.comp le_rfl (hij.trans hjl) (u a) (Φ b))
    (hr : ∀ a b, Φ (a * b) = C.comp (hij.trans hjl) le_rfl (Φ a) (w b)) :
    Frobenius.IsSeparableAlgebra k R := by
  obtain ⟨P⟩ := hP
  obtain ⟨n, y, g, hg, hgy⟩ := hU
  have hc : IsBalanced (k := k) (M := C.car i j hij) (A := R') (N := C.car j l hjl)
      (L := C.car i l (hij.trans hjl)) ((C.comp hij le_rfl).compl₂ v.toLinearMap)
      ((C.comp le_rfl hjl) ∘ₗ v.toLinearMap) (C.comp hij hjl) := by
    refine (C.balanced hij hjl).congr (LinearEquiv.refl k _)
      ({ v.symm.toLinearEquiv with
          toFun := fun t => v.symm t
          invFun := fun t => v t } : C.car j j le_rfl ≃ₗ[k] R')
      (LinearEquiv.refl k _) (LinearEquiv.refl k _) (fun m t => ?_) (fun t m => ?_) (fun _ _ => rfl)
    · exact congrArg (C.comp hij le_rfl m) (v.apply_symm_apply t)
    · exact congrArg (fun z => C.comp le_rfl hjl z m) (v.apply_symm_apply t)
  refine (P.tensor (rU := (C.comp hjl le_rfl).compl₂ w.toLinearMap)
    (lW := (C.comp le_rfl (hij.trans hjl)) ∘ₗ u)
    (rW := (C.comp (hij.trans hjl) le_rfl).compl₂ w.toLinearMap) hc
    (fun a p q => (C.assoc le_rfl hij hjl (u a) p q).symm)
    (fun b p q => C.assoc hij hjl le_rfl p q (w b))
    (fun a b q => ?_) y (fun s => w.symm.toLinearMap ∘ₗ g s) (fun s b q => ?_)
    (fun a b q => (C.assoc le_rfl hjl le_rfl (v a) q (w b)).symm) fun q => ?_).isSeparableAlgebra
      Φ hl hr
  · change C.comp le_rfl hjl (v (a * b)) q = C.comp le_rfl hjl (v a) (C.comp le_rfl hjl (v b) q)
    rw [map_mul]
    exact C.assoc le_rfl le_rfl hjl (v a) (v b) q
  · refine w.injective ?_
    change w (w.symm (g s (C.comp hjl le_rfl q (w b)))) = w (w.symm (g s q) * b)
    rw [map_mul]
    exact (w.apply_symm_apply _).trans ((hg s q (w b)).trans
      (congrArg (fun t => C.comp le_rfl le_rfl t (w b)) (w.apply_symm_apply (g s q)).symm))
  · refine Eq.trans ?_ (hgy q)
    refine Finset.sum_congr rfl fun s _ => congrArg (C.comp hjl le_rfl (y s)) ?_
    exact w.apply_symm_apply (g s q)

end Chain

namespace Family

open Labels

variable {m p : ℕ}

/-- A bilinear map of the factors extends along the product of a partition. -/
theorem exists_map_mul (G : Family k m p) {S T U : Labels m} (h : IsPartition S T U)
    {i j : Fin (p + 1)} (hij : i ≤ j) {Z : Type u} [AddCommMonoid Z] [Module k Z]
    (f : (G.chain S).car i j hij →ₗ[k] (G.chain T).car i j hij →ₗ[k] Z) :
    ∃ g : (G.chain U).car i j hij →ₗ[k] Z, ∀ x z, g (G.mul h hij x z) = f x z := by
  refine ⟨TensorProduct.lift f ∘ₗ (G.mulEquiv h hij).symm.toLinearMap, fun x z => ?_⟩
  have e : (G.mulEquiv h hij).symm (G.mul h hij x z) = x ⊗ₜ[k] z :=
    (LinearEquiv.symm_apply_eq _).2 (TensorProduct.lift.tmul x z).symm
  simp [e]

/-- A product of two maps linear over the algebras on the right is linear over the algebra of the
union on the right. -/
theorem mul_map_comp_right (G : Family k m p) {S T U : Labels m} (h : IsPartition S T U)
    {i j : Fin (p + 1)} (hij : i ≤ j) {f : (G.chain S).car i j hij →ₗ[k] (G.chain S).car j j le_rfl}
    {g : (G.chain T).car i j hij →ₗ[k] (G.chain T).car j j le_rfl}
    {F : (G.chain U).car i j hij →ₗ[k] (G.chain U).car j j le_rfl}
    (hF : ∀ x z, F (G.mul h hij x z) = G.mul h le_rfl (f x) (g z))
    (hf : ∀ x b, f ((G.chain S).comp hij le_rfl x b) = (G.chain S).comp le_rfl le_rfl (f x) b)
    (hg : ∀ z b, g ((G.chain T).comp hij le_rfl z b) = (G.chain T).comp le_rfl le_rfl (g z) b)
    (z : (G.chain U).car i j hij) (b : (G.chain U).car j j le_rfl) :
    F ((G.chain U).comp hij le_rfl z b) = (G.chain U).comp le_rfl le_rfl (F z) b := by
  induction z using mul_induction h hij with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | mul x z =>
    induction b using mul_induction h (le_refl j) with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | mul b₁ b₂ => rw [G.interchange h hij le_rfl, hF, hF, G.interchange h le_rfl le_rfl, hf, hg]

/-- A product of two maps linear over the algebras on the left is linear over the algebra of the
union on the left. -/
theorem mul_map_comp_left (G : Family k m p) {S T U : Labels m} (h : IsPartition S T U)
    {i j : Fin (p + 1)} (hij : i ≤ j) {f : (G.chain S).car i j hij →ₗ[k] (G.chain S).car i i le_rfl}
    {g : (G.chain T).car i j hij →ₗ[k] (G.chain T).car i i le_rfl}
    {F : (G.chain U).car i j hij →ₗ[k] (G.chain U).car i i le_rfl}
    (hF : ∀ x z, F (G.mul h hij x z) = G.mul h le_rfl (f x) (g z))
    (hf : ∀ b x, f ((G.chain S).comp le_rfl hij b x) = (G.chain S).comp le_rfl le_rfl b (f x))
    (hg : ∀ b z, g ((G.chain T).comp le_rfl hij b z) = (G.chain T).comp le_rfl le_rfl b (g z))
    (b : (G.chain U).car i i le_rfl) (z : (G.chain U).car i j hij) :
    F ((G.chain U).comp le_rfl hij b z) = (G.chain U).comp le_rfl le_rfl b (F z) := by
  induction z using mul_induction h hij with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | mul x z =>
    induction b using mul_induction h (le_refl i) with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | mul b₁ b₂ => rw [G.interchange h le_rfl hij, hF, hF, G.interchange h le_rfl le_rfl, hf, hg]

/-- Whiskering a dual basis on the right by a constant edge gives a compatible one. -/
theorem hasRightBasis_mul (G : Family k m 1) {S T U : Labels m} (h : IsPartition S T U)
    {X : Chain k 0}
    (φ : (Chain.restrict (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj X ≅ G.chain S)
    (hT : ∃ (n : ℕ) (y : Fin n → (G.chain T).car 0 1 (Fin.zero_le 1))
      (g : Fin n → ((G.chain T).car 0 1 (Fin.zero_le 1) →ₗ[k] (G.chain T).car 1 1 le_rfl)),
      (∀ s x b, g s ((G.chain T).comp (Fin.zero_le 1) le_rfl x b) =
          (G.chain T).comp le_rfl le_rfl (g s x) b) ∧
        ∀ x, ∑ s, (G.chain T).comp (Fin.zero_le 1) le_rfl (y s) (g s x) = x)
    {u : X.car 0 0 le_rfl →ₗ[k] (G.chain U).car 0 0 le_rfl}
    {v : X.car 0 0 le_rfl →ₗ[k] (G.chain U).car 1 1 le_rfl}
    (hu : ∀ a, u a = G.mul h le_rfl (Chain.Hom.app φ.hom (le_refl (0 : Fin 2)) a)
      ((G.chain T).one 0))
    (hv : ∀ a, v a = G.mul h le_rfl (Chain.Hom.app φ.hom (le_refl (1 : Fin 2)) a)
      ((G.chain T).one 1)) :
    (G.chain U).HasRightBasis (R := X.car 0 0 le_rfl) (Fin.zero_le 1) u v := by
  obtain ⟨n, y, g, hg, hy⟩ := hT
  let φ₀ : X.car 0 0 le_rfl →ₗ[k] (G.chain S).car 0 0 le_rfl :=
    Chain.Hom.app φ.hom (le_refl (0 : Fin 2))
  let φ₁ : X.car 0 0 le_rfl →ₗ[k] (G.chain S).car 1 1 le_rfl :=
    Chain.Hom.app φ.hom (le_refl (1 : Fin 2))
  let φe : X.car 0 0 le_rfl →ₗ[k] (G.chain S).car 0 1 (Fin.zero_le 1) :=
    Chain.Hom.app φ.hom (Fin.zero_le (1 : Fin 2))
  let ψ : (G.chain S).car 0 1 (Fin.zero_le 1) →ₗ[k] X.car 0 0 le_rfl :=
    Chain.Hom.app φ.inv (Fin.zero_le (1 : Fin 2))
  have hφψ : ∀ x, φe (ψ x) = x := Chain.hom_app_inv_app φ (Fin.zero_le (1 : Fin 2))
  have hψφ : ∀ b, ψ (φe b) = b := Chain.inv_app_hom_app φ (Fin.zero_le (1 : Fin 2))
  have hl : ∀ a b, φe (X.comp le_rfl le_rfl a b) =
      (G.chain S).comp le_rfl (Fin.zero_le 1) (φ₀ a) (φe b) :=
    φ.hom.map_comp (le_refl (0 : Fin 2)) (Fin.zero_le (1 : Fin 2))
  have hr : ∀ a b, φe (X.comp le_rfl le_rfl a b) =
      (G.chain S).comp (Fin.zero_le 1) le_rfl (φe a) (φ₁ b) :=
    φ.hom.map_comp (Fin.zero_le (1 : Fin 2)) (le_refl (1 : Fin 2))
  have h₁ : ∀ a b, φ₁ (X.comp le_rfl le_rfl a b) =
      (G.chain S).comp le_rfl le_rfl (φ₁ a) (φ₁ b) :=
    φ.hom.map_comp (le_refl (1 : Fin 2)) (le_refl (1 : Fin 2))
  choose g' hg' using fun s =>
    exists_map_mul G h (Fin.zero_le (1 : Fin 2)) ((G.mul h le_rfl).compl₁₂ (φ₁ ∘ₗ ψ) (g s))
  simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply] at hg'
  have hu' : ∀ a, u a = G.mul h le_rfl (φ₀ a) ((G.chain T).one 0) := hu
  have hv' : ∀ a, v a = G.mul h le_rfl (φ₁ a) ((G.chain T).one 1) := hv
  refine ⟨n, fun s => G.mul h (Fin.zero_le 1) (φe (X.one 0)) (y s), g',
    fun s => mul_map_comp_right G h (Fin.zero_le 1) (f := φ₁ ∘ₗ ψ) (g := g s) (hg' s)
      (fun x b => ?_) (hg s), fun s a z => ?_, fun s a => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a, φ₁ a = b := (φ.hom.bijective 1).2 b
    conv_lhs => rw [← hφψ x, ← hr, LinearMap.comp_apply, hψφ, h₁]
    rfl
  · induction z using mul_induction h (Fin.zero_le (1 : Fin 2)) with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | mul x z =>
      rw [hu', hv', G.interchange h le_rfl (Fin.zero_le 1), hg', hg',
        G.interchange h le_rfl le_rfl, (G.chain T).one_comp, (G.chain T).one_comp]
      refine congrArg (fun t => G.mul h le_rfl t (g s z)) ?_
      conv_lhs => rw [← hφψ x, ← hl, hψφ, h₁]
  · rw [hu', hv', G.interchange h le_rfl (Fin.zero_le 1), G.interchange h (Fin.zero_le 1) le_rfl,
      (G.chain T).one_comp, (G.chain T).comp_one, ← hr, ← hl, X.comp_one, X.one_comp]
  · induction z using mul_induction h (Fin.zero_le (1 : Fin 2)) with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, Finset.sum_add_distrib, hz, hz']
    | mul x z =>
      conv_rhs => rw [← hφψ x, ← X.one_comp le_rfl (ψ x), hr, ← hy z, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hg', G.interchange h (Fin.zero_le 1) le_rfl]

/-- Whiskering a dual basis on the left by a constant edge gives a compatible one. -/
theorem hasLeftBasis_mul (G : Family k m 1) {T S U : Labels m} (h : IsPartition T S U)
    {X : Chain k 0}
    (φ : (Chain.restrict (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj X ≅ G.chain S)
    (hT : ∃ (n : ℕ) (y : Fin n → (G.chain T).car 0 1 (Fin.zero_le 1))
      (g : Fin n → ((G.chain T).car 0 1 (Fin.zero_le 1) →ₗ[k] (G.chain T).car 0 0 le_rfl)),
      (∀ s b x, g s ((G.chain T).comp le_rfl (Fin.zero_le 1) b x) =
          (G.chain T).comp le_rfl le_rfl b (g s x)) ∧
        ∀ x, ∑ s, (G.chain T).comp le_rfl (Fin.zero_le 1) (g s x) (y s) = x)
    {u : X.car 0 0 le_rfl →ₗ[k] (G.chain U).car 0 0 le_rfl}
    {v : X.car 0 0 le_rfl →ₗ[k] (G.chain U).car 1 1 le_rfl}
    (hu : ∀ a, u a = G.mul h le_rfl ((G.chain T).one 0)
      (Chain.Hom.app φ.hom (le_refl (0 : Fin 2)) a))
    (hv : ∀ a, v a = G.mul h le_rfl ((G.chain T).one 1)
      (Chain.Hom.app φ.hom (le_refl (1 : Fin 2)) a)) :
    (G.chain U).HasLeftBasis (R := X.car 0 0 le_rfl) (Fin.zero_le 1) u v := by
  obtain ⟨n, y, g, hg, hy⟩ := hT
  let φ₀ : X.car 0 0 le_rfl →ₗ[k] (G.chain S).car 0 0 le_rfl :=
    Chain.Hom.app φ.hom (le_refl (0 : Fin 2))
  let φ₁ : X.car 0 0 le_rfl →ₗ[k] (G.chain S).car 1 1 le_rfl :=
    Chain.Hom.app φ.hom (le_refl (1 : Fin 2))
  let φe : X.car 0 0 le_rfl →ₗ[k] (G.chain S).car 0 1 (Fin.zero_le 1) :=
    Chain.Hom.app φ.hom (Fin.zero_le (1 : Fin 2))
  let ψ : (G.chain S).car 0 1 (Fin.zero_le 1) →ₗ[k] X.car 0 0 le_rfl :=
    Chain.Hom.app φ.inv (Fin.zero_le (1 : Fin 2))
  have hφψ : ∀ x, φe (ψ x) = x := Chain.hom_app_inv_app φ (Fin.zero_le (1 : Fin 2))
  have hψφ : ∀ b, ψ (φe b) = b := Chain.inv_app_hom_app φ (Fin.zero_le (1 : Fin 2))
  have hl : ∀ a b, φe (X.comp le_rfl le_rfl a b) =
      (G.chain S).comp le_rfl (Fin.zero_le 1) (φ₀ a) (φe b) :=
    φ.hom.map_comp (le_refl (0 : Fin 2)) (Fin.zero_le (1 : Fin 2))
  have hr : ∀ a b, φe (X.comp le_rfl le_rfl a b) =
      (G.chain S).comp (Fin.zero_le 1) le_rfl (φe a) (φ₁ b) :=
    φ.hom.map_comp (Fin.zero_le (1 : Fin 2)) (le_refl (1 : Fin 2))
  have h₀ : ∀ a b, φ₀ (X.comp le_rfl le_rfl a b) =
      (G.chain S).comp le_rfl le_rfl (φ₀ a) (φ₀ b) :=
    φ.hom.map_comp (le_refl (0 : Fin 2)) (le_refl (0 : Fin 2))
  choose g' hg' using fun s =>
    exists_map_mul G h (Fin.zero_le (1 : Fin 2)) ((G.mul h le_rfl).compl₁₂ (g s) (φ₀ ∘ₗ ψ))
  simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply] at hg'
  have hu' : ∀ a, u a = G.mul h le_rfl ((G.chain T).one 0) (φ₀ a) := hu
  have hv' : ∀ a, v a = G.mul h le_rfl ((G.chain T).one 1) (φ₁ a) := hv
  refine ⟨n, fun s => G.mul h (Fin.zero_le 1) (y s) (φe (X.one 0)), g',
    fun s => mul_map_comp_left G h (Fin.zero_le 1) (f := g s) (g := φ₀ ∘ₗ ψ) (hg' s) (hg s)
      (fun b x => ?_), fun s z a => ?_, fun s a => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a, φ₀ a = b := (φ.hom.bijective 0).2 b
    conv_lhs => rw [← hφψ x, ← hl, LinearMap.comp_apply, hψφ, h₀]
    rfl
  · induction z using mul_induction h (Fin.zero_le (1 : Fin 2)) with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
    | mul z x =>
      rw [hu', hv', G.interchange h (Fin.zero_le 1) le_rfl, hg', hg',
        G.interchange h le_rfl le_rfl, (G.chain T).comp_one, (G.chain T).comp_one]
      refine congrArg (G.mul h le_rfl (g s z)) ?_
      conv_lhs => rw [← hφψ x, ← hr, hψφ, h₀]
  · rw [hu', hv', G.interchange h le_rfl (Fin.zero_le 1), G.interchange h (Fin.zero_le 1) le_rfl,
      (G.chain T).one_comp, (G.chain T).comp_one, ← hr, ← hl, X.comp_one, X.one_comp]
  · induction z using mul_induction h (Fin.zero_le (1 : Fin 2)) with
    | zero => simp
    | add z z' hz hz' =>
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, hz, hz']
    | mul z x =>
      conv_rhs =>
        rw [← hφψ x, ← X.comp_one le_rfl (ψ x), hl, ← hy z, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hg', G.interchange h le_rfl (Fin.zero_le 1)]

variable (G : Family k m p) {L₁ L₂ L₃ L₁₂ L₂₃ U : Labels m}

/-- The algebra of the outer left set acts on a triple product through the first factor. -/
theorem mul_triple_left (hr : IsPartition L₁ L₂₃ U) {i : Fin (p + 1)}
    (a a' : (G.chain L₁).car i i le_rfl) (w : (G.chain L₂₃).car i i le_rfl) :
    G.mul hr le_rfl ((G.chain L₁).comp le_rfl le_rfl a a') w = (G.chain U).comp le_rfl le_rfl
      (G.mul hr le_rfl a ((G.chain L₂₃).one i)) (G.mul hr le_rfl a' w) := by
  rw [G.interchange hr le_rfl le_rfl, (G.chain L₂₃).one_comp]

/-- The algebra of the outer right set acts on a triple product through the last factor. -/
theorem mul_triple_right (h₁₂ : IsPartition L₁ L₂ L₁₂) (h₂₃ : IsPartition L₂ L₃ L₂₃)
    (hl : IsPartition L₁₂ L₃ U) (hr : IsPartition L₁ L₂₃ U) {i : Fin (p + 1)}
    (a : (G.chain L₁).car i i le_rfl) (b : (G.chain L₂).car i i le_rfl)
    (c c' : (G.chain L₃).car i i le_rfl) :
    G.mul hr le_rfl a (G.mul h₂₃ le_rfl b ((G.chain L₃).comp le_rfl le_rfl c' c)) =
      (G.chain U).comp le_rfl le_rfl (G.mul hr le_rfl a (G.mul h₂₃ le_rfl b c'))
        (G.mul hl le_rfl ((G.chain L₁₂).one i) c) := by
  rw [← G.mul_assoc h₁₂ h₂₃ hl hr, ← G.mul_assoc h₁₂ h₂₃ hl hr, G.interchange hl le_rfl le_rfl,
    (G.chain L₁₂).comp_one]

/-- A triple product is the middle factor between the outer two. -/
theorem mul_triple_middle (h₁₂ : IsPartition L₁ L₂ L₁₂) (h₂₃ : IsPartition L₂ L₃ L₂₃)
    (hl : IsPartition L₁₂ L₃ U) (hr : IsPartition L₁ L₂₃ U) {i : Fin (p + 1)}
    (a : (G.chain L₁).car i i le_rfl) (b : (G.chain L₂).car i i le_rfl)
    (c : (G.chain L₃).car i i le_rfl) :
    (G.chain U).comp le_rfl le_rfl (G.mul hr le_rfl a ((G.chain L₂₃).one i))
      ((G.chain U).comp le_rfl le_rfl
        (G.mul hr le_rfl ((G.chain L₁).one i) (G.mul h₂₃ le_rfl b ((G.chain L₃).one i)))
        (G.mul hl le_rfl ((G.chain L₁₂).one i) c)) =
      G.mul hr le_rfl a (G.mul h₂₃ le_rfl b c) := by
  rw [← mul_triple_right G h₁₂ h₂₃ hl hr, (G.chain L₃).one_comp, ← mul_triple_left,
    (G.chain L₁).comp_one]

/-- The algebra of a union of three sets as the tensor product of the three algebras. -/
def tripleEquiv (h₂₃ : IsPartition L₂ L₃ L₂₃) (hr : IsPartition L₁ L₂₃ U) (i : Fin (p + 1)) :
    ((G.chain L₁).vertexAlg i).carrier ⊗[k]
        ((G.chain L₂).car i i le_rfl ⊗[k] ((G.chain L₃).vertexAlg i).carrier) ≃ₗ[k]
      (G.chain U).car i i le_rfl :=
  (TensorProduct.congr (LinearEquiv.refl k _)
    (LinearEquiv.ofBijective _ (G.bijective h₂₃ (le_refl i)))).trans
    (LinearEquiv.ofBijective _ (G.bijective hr (le_refl i)))

/-- The triple product on pure tensors. -/
theorem tripleEquiv_tmul (h₂₃ : IsPartition L₂ L₃ L₂₃) (hr : IsPartition L₁ L₂₃ U)
    (i : Fin (p + 1)) (a : (G.chain L₁).car i i le_rfl) (b : (G.chain L₂).car i i le_rfl)
    (c : (G.chain L₃).car i i le_rfl) :
    tripleEquiv G h₂₃ hr i (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      G.mul hr le_rfl a (G.mul h₂₃ le_rfl b c) :=
  rfl

/-- The sandwich by the outer two algebras is the triple product. -/
theorem sandwich_eq_tripleEquiv (h₁₂ : IsPartition L₁ L₂ L₁₂) (h₂₃ : IsPartition L₂ L₃ L₂₃)
    (hl : IsPartition L₁₂ L₃ U) (hr : IsPartition L₁ L₂₃ U) (i : Fin (p + 1))
    {v : ((G.chain L₁).vertexAlg i).carrier →ₗ[k] (G.chain U).car i i le_rfl}
    {v' : ((G.chain L₃).vertexAlg i).carrier →ₗ[k] (G.chain U).car i i le_rfl}
    (hv : ∀ a, v a = G.mul hr le_rfl a ((G.chain L₂₃).one i))
    (hv' : ∀ c, v' c = G.mul hl le_rfl ((G.chain L₁₂).one i) c)
    (t : ((G.chain L₁).vertexAlg i).carrier ⊗[k]
      ((G.chain L₂).car i i le_rfl ⊗[k] ((G.chain L₃).vertexAlg i).carrier)) :
    sandwich (X := (G.chain U).car i i le_rfl) (V := (G.chain L₂).car i i le_rfl)
      (((G.chain U).comp le_rfl le_rfl) ∘ₗ v) (((G.chain U).comp le_rfl le_rfl).compl₂ v')
      (G.mul hr le_rfl ((G.chain L₁).one i) ∘ₗ
        (G.mul h₂₃ le_rfl).flip ((G.chain L₃).one i)) t = tripleEquiv G h₂₃ hr i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      rw [sandwich_tmul, LinearMap.comp_apply, LinearMap.compl₂_apply, hv, hv']
      exact (mul_triple_middle G h₁₂ h₂₃ hl hr a b c).trans (tripleEquiv_tmul G h₂₃ hr i a b c).symm
    | add z z' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
  | add t t' h h' => simp only [map_add, h, h']

/-- The algebra of a union of three sets is split over the algebras of the outer two. -/
theorem nonempty_splitBy (h₁₂ : IsPartition L₁ L₂ L₁₂) (h₂₃ : IsPartition L₂ L₃ L₂₃)
    (hl : IsPartition L₁₂ L₃ U) (hr : IsPartition L₁ L₂₃ U) (i : Fin (p + 1))
    {v : ((G.chain L₁).vertexAlg i).carrier →ₗ[k] (G.chain U).car i i le_rfl}
    {v' : ((G.chain L₃).vertexAlg i).carrier →ₗ[k] (G.chain U).car i i le_rfl}
    (hv : ∀ a, v a = G.mul hr le_rfl a ((G.chain L₂₃).one i))
    (hv' : ∀ c, v' c = G.mul hl le_rfl ((G.chain L₁₂).one i) c) :
    Nonempty ((G.chain U).SplitBy (le_refl i) v v') := by
  let V := (G.chain L₂).car i i le_rfl
  let gen : V →ₗ[k] (G.chain U).car i i le_rfl :=
    G.mul hr le_rfl ((G.chain L₁).one i) ∘ₗ (G.mul h₂₃ le_rfl).flip ((G.chain L₃).one i)
  let e : ((G.chain L₁).vertexAlg i).carrier ⊗[k] (V ⊗[k] ((G.chain L₃).vertexAlg i).carrier) ≃ₗ[k]
      (G.chain U).car i i le_rfl := tripleEquiv G h₂₃ hr i
  have he : ∀ a b c, e (a ⊗ₜ (b ⊗ₜ c)) = G.mul hr le_rfl a (G.mul h₂₃ le_rfl b c) :=
    tripleEquiv_tmul G h₂₃ hr i
  have hl' : ∀ a t, e (freeLeft ((G.chain L₃).vertexAlg i).carrier V a t) =
      (G.chain U).comp le_rfl le_rfl (v a) (e t) := fun a t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a' z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b c =>
        rw [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, he, he, hv]
        exact mul_triple_left G hr a a' _
      | add z z' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
    | add t t' h h' => simp only [map_add, h, h']
  have hr' : ∀ c t, e (freeRight ((G.chain L₁).vertexAlg i).carrier V c t) =
      (G.chain U).comp le_rfl le_rfl (e t) (v' c) := fun c t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b c' =>
        simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply, he]
        rw [hv']
        exact mul_triple_right G h₁₂ h₂₃ hl hr a b c c'
      | add z z' h h' => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h, h']
    | add t t' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  refine ⟨{ V := V
            gen := gen
            sec := e.symm.toLinearMap
            sec_left := ?_
            sec_right := ?_
            total := ?_ }⟩
  · intro a x
    obtain ⟨t, rfl⟩ := e.surjective x
    refine e.injective ?_
    change e (e.symm ((G.chain U).comp le_rfl le_rfl (v a) (e t))) =
      e (freeLeft _ V a (e.symm (e t)))
    rw [e.apply_symm_apply, e.symm_apply_apply, hl']
  · intro c x
    obtain ⟨t, rfl⟩ := e.surjective x
    refine e.injective ?_
    change e (e.symm ((G.chain U).comp le_rfl le_rfl (e t) (v' c))) =
      e (freeRight _ V c (e.symm (e t)))
    rw [e.apply_symm_apply, e.symm_apply_apply, hr']
  · intro x
    obtain ⟨t, rfl⟩ := e.surjective x
    change sandwich (X := (G.chain U).car i i le_rfl) (V := V) _ _ gen (e.symm (e t)) = e t
    rw [e.symm_apply_apply]
    exact sandwich_eq_tripleEquiv G h₁₂ h₂₃ hl hr i hv hv' t

end Family

end StandardForms.AnySize.Algebras
