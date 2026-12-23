import Canon.Published2.TemperleyLieb.PartialTrace
import Canon.TemperleyLieb.MarkovTrace
import Canon.TensorCat.PartialTrace
import Canon.Lemmas.TemperleyLieb.LastStrandClosure
import Canon.Lemmas.TemperleyLieb.Pivotal
import Canon.Lemmas.TemperleyLieb.TensorUnit
import Mathlib.Tactic

/-!
# Tests for the partial traces of the Temperley–Lieb category
-/

namespace Published2.TemperleyLieb.PartialTraceSanity

open CategoryTheory MonoidalCategory TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {m n m' n' : ℕ}

/-- On the Temperley–Lieb algebra the partial trace over one strand is the closure of the last
strand that is used for the encircling operator. -/
theorem partialTrace_one_eq_closeLast (δ : k) (n : ℕ) (x : TL k δ (n + 1)) :
    partialTrace δ n n 1 x = closeLast δ n x :=
  rfl

/-- Closing the last strand is the partial trace of the Temperley–Lieb algebras. -/
private theorem close_eq_ptrace (δ : k) (x : Diagram (n + 1) (n + 1) →₀ k) :
    compose δ (Finsupp.single ((Diagram.id n).tensor Diagram.arcUp) 1)
        (compose δ (tensorLin x (Finsupp.single (Diagram.id 1) 1))
          (Finsupp.single ((Diagram.id n).tensor Diagram.arcDown) 1)) = ptrace δ n x := by
  have h1 : Diagram.arcUp = Diagram.cup := Subtype.ext (by decide)
  have h2 : Diagram.arcDown = Diagram.cap := Subtype.ext (by decide)
  rw [h1, h2, compose_id_tensor_cup_cap]

/-- A morphism slides over a cup on its right. -/
private theorem compose_tensor_arcUp (δ : k) (g : Diagram m' m →₀ k) :
    compose δ g (Finsupp.single ((Diagram.id m).tensor Diagram.arcUp) 1) =
      compose δ (Finsupp.single ((Diagram.id m').tensor Diagram.arcUp) 1)
        (tensorLin (tensorLin g (Finsupp.single (Diagram.id 1) 1))
          (Finsupp.single (Diagram.id 1) 1)) := by
  have h1 := compose_tensorLin δ g (Finsupp.single (Diagram.id m) 1)
    (Finsupp.single (Diagram.id 0) 1) (Finsupp.single Diagram.arcUp 1)
  have h2 := compose_tensorLin δ (Finsupp.single (Diagram.id m') 1) g
    (Finsupp.single Diagram.arcUp 1) (Finsupp.single (Diagram.id (1 + 1)) 1)
  rw [tensorLin_id_zero, tensorLin_single_single, mul_one, compose_id_right, compose_id_left] at h1
  rw [tensorLin_single_single, mul_one, compose_id_right, compose_id_left, ← tensorLin_id_id,
    ← tensorLin_tensorLin_one] at h2
  exact h1.trans h2.symm

/-- A morphism slides under a cap on its right. -/
private theorem compose_tensor_arcDown (δ : k) (h : Diagram n n' →₀ k) :
    compose δ (Finsupp.single ((Diagram.id n).tensor Diagram.arcDown) 1) h =
      compose δ (tensorLin (tensorLin h (Finsupp.single (Diagram.id 1) 1))
          (Finsupp.single (Diagram.id 1) 1))
        (Finsupp.single ((Diagram.id n').tensor Diagram.arcDown) 1) := by
  have h1 := compose_tensorLin δ (Finsupp.single (Diagram.id n) 1) h
    (Finsupp.single Diagram.arcDown 1) (Finsupp.single (Diagram.id 0) 1)
  have h2 := compose_tensorLin δ h (Finsupp.single (Diagram.id n') 1)
    (Finsupp.single (Diagram.id (1 + 1)) 1) (Finsupp.single Diagram.arcDown 1)
  rw [tensorLin_id_zero, tensorLin_single_single, mul_one, compose_id_right, compose_id_left] at h1
  rw [tensorLin_single_single, mul_one, compose_id_right, compose_id_left, ← tensorLin_id_id,
    ← tensorLin_tensorLin_one] at h2
  exact h1.trans h2.symm

/-- Morphisms of the first strands can be taken out of the closure of the last strand. -/
private theorem close_compose (δ : k) (g : Diagram m' m →₀ k) (f : Diagram (m + 1) (n + 1) →₀ k)
    (h : Diagram n n' →₀ k) :
    compose δ (Finsupp.single ((Diagram.id m').tensor Diagram.arcUp) 1)
        (compose δ (tensorLin (compose δ (tensorLin g (Finsupp.single (Diagram.id 1) 1))
            (compose δ f (tensorLin h (Finsupp.single (Diagram.id 1) 1))))
            (Finsupp.single (Diagram.id 1) 1))
          (Finsupp.single ((Diagram.id n').tensor Diagram.arcDown) 1)) =
      compose δ g (compose δ (compose δ (Finsupp.single ((Diagram.id m).tensor Diagram.arcUp) 1)
        (compose δ (tensorLin f (Finsupp.single (Diagram.id 1) 1))
          (Finsupp.single ((Diagram.id n).tensor Diagram.arcDown) 1))) h) := by
  have t : ∀ {a b c : ℕ} (x : Diagram a b →₀ k) (y : Diagram b c →₀ k),
      tensorLin (compose δ x y) (Finsupp.single (Diagram.id 1) 1) =
        compose δ (tensorLin x (Finsupp.single (Diagram.id 1) 1))
          (tensorLin y (Finsupp.single (Diagram.id 1) 1)) := fun x y => by
    rw [compose_tensorLin, compose_id_left]
  rw [t, t]
  simp only [compose_assoc]
  rw [← compose_tensor_arcDown, ← compose_assoc, ← compose_tensor_arcUp]
  simp only [compose_assoc]

/-- A morphism with `j + 1` strands on its right. -/
private theorem whiskerRight_succ (δ : k) (j : ℕ) (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    x ▷ TLCat.obj k δ (j + 1) =
      tensorLin (tensorLin x (Finsupp.single (Diagram.id j) 1)) (Finsupp.single (Diagram.id 1) 1) :=
  (congrArg (tensorLin x) (tensorLin_id_id j 1).symm).trans (tensorLin_tensorLin_one _ _ _).symm

/-- **Bimodule property.** Morphisms of the first strands can be taken out of the partial trace. -/
theorem partialTrace_comp_comp (δ : k) (j : ℕ) (g : TLCat.obj k δ m' ⟶ TLCat.obj k δ m)
    (f : TLCat.obj k δ (m + j) ⟶ TLCat.obj k δ (n + j)) (h : TLCat.obj k δ n ⟶ TLCat.obj k δ n') :
    partialTrace δ m' n' j (g ▷ TLCat.obj k δ j ≫ f ≫ h ▷ TLCat.obj k δ j) =
      g ≫ partialTrace δ m n j f ≫ h := by
  induction j with
  | zero =>
    exact congrArg₂ (fun x y => compose δ x (compose δ f y)) (tensorLin_id_zero g)
      (tensorLin_id_zero h)
  | succ j ih =>
    refine Eq.trans ?_ (ih (partialTrace δ (m + j) (n + j) 1 f))
    refine congrArg (partialTrace δ m' n' j) (Eq.trans ?_ (close_compose δ _ _ _))
    rw [whiskerRight_succ, whiskerRight_succ]
    rfl

/-- The closure of a vertical strand is a loop. -/
private theorem close_tensor_id (δ : k) (x : Diagram m n →₀ k) :
    compose δ (Finsupp.single ((Diagram.id m).tensor Diagram.arcUp) 1)
        (compose δ (tensorLin (tensorLin x (Finsupp.single (Diagram.id 1) 1))
            (Finsupp.single (Diagram.id 1) 1))
          (Finsupp.single ((Diagram.id n).tensor Diagram.arcDown) 1)) = δ • x := by
  have h := ptrace_tensorLin_id δ (Finsupp.single (Diagram.id n) (1 : k))
  rw [← close_eq_ptrace, tensorLin_id_id, tensorLin_id_id, compose_id_left] at h
  rw [← compose_assoc, ← compose_tensor_arcUp, compose_assoc, h, map_smul, compose_id_right]

/-- **Strands that are closed without anything on them.** If the last `j` strands are vertical, then
each of them is closed to a loop. -/
theorem partialTrace_whiskerRight (δ : k) (j : ℕ) (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    partialTrace δ m n j (f ▷ TLCat.obj k δ j) = δ ^ j • f := by
  induction j with
  | zero => exact (tensorLin_id_zero f).trans (by rw [pow_zero, one_smul])
  | succ j ih =>
    refine (congrArg (partialTrace δ m n (j + 1)) (whiskerRight_succ δ j f)).trans ?_
    refine (congrArg (partialTrace δ m n j) (close_tensor_id δ _)).trans ?_
    refine ((partialTrace δ m n j).map_smul δ _).trans ((congrArg (δ • ·) ih).trans ?_)
    rw [smul_smul, ← pow_succ']

/-- **Conditional expectation.** A morphism of the first strands is its own expectation. -/
theorem expectation_whiskerRight (δ : kˣ) (j : ℕ)
    (f : TLCat.obj k (δ : k) m ⟶ TLCat.obj k (δ : k) n) :
    expectation δ m n j (f ▷ TLCat.obj k (δ : k) j) = f := by
  refine (congrArg (((δ⁻¹ : kˣ) : k) ^ j • ·) (partialTrace_whiskerRight (δ : k) j f)).trans ?_
  rw [smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]

/-- **Conditional expectation.** Morphisms of the first strands can be taken out. -/
theorem expectation_comp_comp (δ : kˣ) (j : ℕ) (g : TLCat.obj k (δ : k) m' ⟶ TLCat.obj k (δ : k) m)
    (f : TLCat.obj k (δ : k) (m + j) ⟶ TLCat.obj k (δ : k) (n + j))
    (h : TLCat.obj k (δ : k) n ⟶ TLCat.obj k (δ : k) n') :
    expectation δ m' n' j (g ▷ TLCat.obj k (δ : k) j ≫ f ≫ h ▷ TLCat.obj k (δ : k) j) =
      g ≫ expectation δ m n j f ≫ h := by
  refine (congrArg (((δ⁻¹ : kˣ) : k) ^ j • ·) (partialTrace_comp_comp (δ : k) j g f h)).trans ?_
  rw [← Linear.comp_smul, ← Linear.smul_comp]
  rfl

/-- **The Markov trace** of the partial trace is the Markov trace: all strands are closed in the
end. -/
theorem markovTrace_partialTrace (δ : k) (n j : ℕ) (x : TL k δ (n + j)) :
    markovTrace k δ n (partialTrace δ n n j x) = markovTrace k δ (n + j) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine (ih (partialTrace δ (n + j) (n + j) 1 x)).trans ?_
    exact (congrArg (markovTrace k δ (n + j)) (close_eq_ptrace δ x)).trans (markovTrace_ptrace δ x)

/-- **A value.** The partial trace over the last strand of the last generator is the identity. -/
theorem partialTrace_gen (δ : k) (n : ℕ) :
    partialTrace δ (n + 1) (n + 1) 1 (TL.gen k δ n (Nat.lt_succ_self (n + 1))) =
      𝟙 (TLCat.obj k δ (n + 1)) :=
  (close_eq_ptrace δ _).trans (TL.ptrace_gen δ n)

/-- **Pivotal categories.** On endomorphisms the partial trace over one strand is the partial trace
of the pivotal category of Temperley–Lieb diagrams. -/
theorem partialTracePlus_eq (δ : k) (n : ℕ)
    (ψ : 𝟭 (TLCat k δ) ≅ doubleDualFunctor (TLCat k δ))
    (hψ : ∀ X, ψ.hom.app X = (PivotalCategoryB.pivotalIso X).hom)
    (f : TLCat.obj k δ n ⊗ TLCat.obj k δ 1 ⟶ TLCat.obj k δ n ⊗ TLCat.obj k δ 1) :
    TensorCat.partialTracePlus ψ f = partialTrace δ n n 1 f := by
  have h : (ψ.hom.app (TLCat.obj k δ 1)) ▷ ((TLCat.obj k δ 1)ᘁ : TLCat k δ) ≫
      ε_ ((TLCat.obj k δ 1)ᘁ : TLCat k δ) (((TLCat.obj k δ 1)ᘁ : TLCat k δ)ᘁ : TLCat k δ) =
      (Finsupp.single (Diagram.rainbowCap 1) 1 : Diagram (1 + 1) 0 →₀ k) := by
    rw [hψ]
    exact PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation (TLCat.exactPairing 1)
  have c1 : Diagram.rainbowCup 1 = Diagram.arcUp := Subtype.ext (by decide)
  have c2 : Diagram.rainbowCap 1 = Diagram.arcDown := Subtype.ext (by decide)
  have h1 : (TLCat.obj k δ n) ◁ η_ (TLCat.obj k δ 1) ((TLCat.obj k δ 1)ᘁ : TLCat k δ) =
      (Finsupp.single ((Diagram.id n).tensor Diagram.arcUp) 1 : Diagram n (n + 1 + 1) →₀ k) := by
    refine (tensorLin_single_single (k := k) (Diagram.id n) (Diagram.rainbowCup 1) 1 1).trans ?_
    rw [c1, mul_one]
  have h2 : (TLCat.obj k δ n) ◁ (Finsupp.single (Diagram.rainbowCap 1) 1 : Diagram (1 + 1) 0 →₀ k) =
      (Finsupp.single ((Diagram.id n).tensor Diagram.arcDown) 1 : Diagram (n + 1 + 1) n →₀ k) := by
    refine (tensorLin_single_single (k := k) (Diagram.id n) (Diagram.rainbowCap 1) 1 1).trans ?_
    rw [c2, mul_one]
  have h4 := (whiskerLeft_comp (TLCat.obj k δ n) _ _).symm.trans
    (congrArg (fun t => TLCat.obj k δ n ◁ t) h)
  refine (congrArg (fun t => (ρ_ (TLCat.obj k δ n)).inv ≫
    TLCat.obj k δ n ◁ η_ (TLCat.obj k δ 1) ((TLCat.obj k δ 1)ᘁ : TLCat k δ) ≫
      (α_ _ _ _).inv ≫ f ▷ ((TLCat.obj k δ 1)ᘁ : TLCat k δ) ≫ (α_ _ _ _).hom ≫ t)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (ρ_ (TLCat.obj k δ n)).hom) h4))).trans ?_
  have h3 : ∀ (a : Diagram n (n + 1 + 1) →₀ k) (b : Diagram (n + 1 + 1) (n + 1 + 1) →₀ k)
      (c : Diagram (n + 1 + 1) n →₀ k),
      compose δ (Finsupp.single (Diagram.id n) 1) (compose δ a
        (compose δ (Finsupp.single (Diagram.id (n + 1 + 1)) 1) (compose δ b
          (compose δ (Finsupp.single (Diagram.id (n + 1 + 1)) 1)
            (compose δ c (Finsupp.single (Diagram.id n) 1)))))) = compose δ a (compose δ b c) := by
    intro a b c
    simp only [compose_id_left, compose_id_right]
  exact (congrArg₂ (fun a c => compose δ (Finsupp.single (Diagram.id n) 1) (compose δ a
    (compose δ (Finsupp.single (Diagram.id (n + 1 + 1)) 1)
      (compose δ (tensorLin f (Finsupp.single (Diagram.id 1) 1))
        (compose δ (Finsupp.single (Diagram.id (n + 1 + 1)) 1)
          (compose δ c (Finsupp.single (Diagram.id n) 1)))))))  h1 h2).trans (h3 _ _ _)

end Published2.TemperleyLieb.PartialTraceSanity
