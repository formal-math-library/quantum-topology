import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction

universe u

open CategoryTheory Bicategory

namespace QT.Witnesses.AlgebraicTopology.SimplicialCategory.FreeAdjunction

/-- The two objects `+` and `−` of the walking adjunction. -/
inductive Obj : Type u
  | plus
  | minus
  deriving DecidableEq

/-- An alternating word of length `n` runs from `a` to `b`: `n` is even iff `a = b`. -/
def Adm (a b : Obj.{u}) (n : ℕ) : Prop := if a = b then n % 2 = 0 else n % 2 = 1

theorem adm_add {a b c : Obj.{u}} {m n : ℕ} (h₁ : Adm a b m) (h₂ : Adm b c n) :
    Adm a c (m + n) := by
  cases a <;> cases b <;> cases c <;> simp [Adm] at * <;> omega

theorem adm_zero {a b : Obj.{u}} (h : Adm a b 0) : a = b := by
  cases a <;> cases b <;> simp [Adm] at *

theorem adm_plus_succ {b : Obj.{u}} {n : ℕ} (h : Adm .plus b (n + 1)) : Adm .minus b n := by
  cases b <;> simp [Adm] at * <;> omega

theorem adm_minus_succ {b : Obj.{u}} {n : ℕ} (h : Adm .minus b (n + 1)) : Adm .plus b n := by
  cases b <;> simp [Adm] at * <;> omega

/-- A 1-cell `a → b`: an alternating word of length `n`, recorded as the map `k ↦ k + n`. -/
structure Cell (a b : Obj.{u}) : Type u where
  /-- The translation by the length. -/
  fn : ℕ → ℕ
  /-- It is a translation by an admissible length. -/
  spec : ∃ n, Adm a b n ∧ ∀ k, fn k = k + n

variable {a b c : Obj.{u}}

/-- The length of a word. -/
def Cell.len (p : Cell a b) : ℕ := p.fn 0

theorem Cell.fn_eq (p : Cell a b) (k : ℕ) : p.fn k = k + p.len := by
  obtain ⟨n, _, h⟩ := p.spec
  simp [Cell.len, h]

theorem Cell.adm (p : Cell a b) : Adm a b p.len := by
  obtain ⟨n, h, h'⟩ := p.spec
  simpa [Cell.len, h'] using h

theorem Cell.ext_len {p q : Cell a b} (h : p.len = q.len) : p = q := by
  obtain ⟨f, hf⟩ := p
  obtain ⟨g, hg⟩ := q
  have : f = g := funext fun k => by
    have h₁ := Cell.fn_eq ⟨f, hf⟩ k
    have h₂ := Cell.fn_eq ⟨g, hg⟩ k
    dsimp only at h₁ h₂
    rw [h₁, h₂, h]
  subst this
  rfl

/-- The empty word. -/
def Cell.id (a : Obj.{u}) : Cell a a := ⟨fun k => k, 0, by simp [Adm], fun _ => rfl⟩

/-- Concatenation of words. -/
def Cell.comp (p : Cell a b) (q : Cell b c) : Cell a c :=
  ⟨fun k => q.fn (p.fn k), p.len + q.len, adm_add p.adm q.adm,
    fun k => by rw [q.fn_eq, p.fn_eq, Nat.add_assoc]⟩

theorem Cell.len_comp (p : Cell a b) (q : Cell b c) : (p.comp q).len = p.len + q.len :=
  q.fn_eq _

/-- The left adjoint `f : + → −`, the word of length one. -/
def fC : Cell.{u} .plus .minus := ⟨fun k => k + 1, 1, by simp [Adm], fun _ => rfl⟩

/-- The right adjoint `g : − → +`, the word of length one. -/
def gC : Cell.{u} .minus .plus := ⟨fun k => k + 1, 1, by simp [Adm], fun _ => rfl⟩

/-- An adjunction in `K` indexed by the two objects: where `f ⊣ g` is sent. -/
structure Interp (K : Type u) [Bicategory.{u, u} K] where
  /-- The images of `+` and `−`. -/
  o : Obj.{u} → K
  /-- The image of `f`. -/
  l : o .plus ⟶ o .minus
  /-- The image of `g`. -/
  r : o .minus ⟶ o .plus
  /-- The adjunction. -/
  adj : Bicategory.Adjunction l r

section

variable {K : Type u} [Bicategory.{u, u} K]

/-- The interpretation of the alternating word of length `n` from `a` to `b`. -/
def word (I : Interp K) : (a b : Obj.{u}) → (n : ℕ) → Adm a b n → (I.o a ⟶ I.o b)
  | .plus, .plus, 0, _ => 𝟙 _
  | .minus, .minus, 0, _ => 𝟙 _
  | .plus, .minus, 0, h => absurd h (by simp [Adm])
  | .minus, .plus, 0, h => absurd h (by simp [Adm])
  | .plus, .minus, 1, _ => I.l
  | .minus, .plus, 1, _ => I.r
  | .plus, .plus, 1, h => absurd h (by simp [Adm])
  | .minus, .minus, 1, h => absurd h (by simp [Adm])
  | .plus, b, n + 2, h => I.l ≫ word I .minus b (n + 1) (adm_plus_succ h)
  | .minus, b, n + 2, h => I.r ≫ word I .plus b (n + 1) (adm_minus_succ h)

variable (I : Interp K)

theorem word_congr {a b : Obj.{u}} {n n' : ℕ} (e : n = n') (h : Adm a b n) (h' : Adm a b n') :
    word I a b n h = word I a b n' h' := by
  subst e
  rfl

variable [Bicategory.Strict K]

theorem word_plus_succ {b : Obj.{u}} (n : ℕ) (h : Adm .plus b (n + 1)) :
    word I .plus b (n + 1) h = I.l ≫ word I .minus b n (adm_plus_succ h) := by
  rcases n with _ | n
  · cases b
    · exact absurd h (by simp [Adm])
    · exact (Bicategory.Strict.comp_id _).symm
  · cases b <;> rfl

theorem word_minus_succ {b : Obj.{u}} (n : ℕ) (h : Adm .minus b (n + 1)) :
    word I .minus b (n + 1) h = I.r ≫ word I .plus b n (adm_minus_succ h) := by
  rcases n with _ | n
  · cases b
    · exact (Bicategory.Strict.comp_id _).symm
    · exact absurd h (by simp [Adm])
  · cases b <;> rfl

theorem word_comp (m : ℕ) : ∀ {a b c : Obj.{u}} {n : ℕ} (h₁ : Adm a b m) (h₂ : Adm b c n)
    (h₃ : Adm a c (m + n)),
    word I a c (m + n) h₃ = word I a b m h₁ ≫ word I b c n h₂ := by
  induction m with
  | zero =>
    intro a b c n h₁ h₂ h₃
    obtain rfl := adm_zero h₁
    rw [word_congr I (Nat.zero_add n) h₃ h₂]
    cases a <;> exact (Bicategory.Strict.id_comp _).symm
  | succ m ih =>
    intro a b c n h₁ h₂ h₃
    have e : m + 1 + n = (m + n) + 1 := by omega
    have h₃' : Adm a c ((m + n) + 1) := e ▸ h₃
    rw [word_congr I e h₃ h₃']
    cases a
    · rw [word_plus_succ, word_plus_succ, ih (adm_plus_succ h₁) h₂, Bicategory.Strict.assoc]
    · rw [word_minus_succ, word_minus_succ, ih (adm_minus_succ h₁) h₂, Bicategory.Strict.assoc]

/-- The interpretation of a 1-cell. -/
def cellI (p : Cell a b) : I.o a ⟶ I.o b := word I a b p.len p.adm

theorem cellI_comp (p : Cell a b) (q : Cell b c) :
    cellI I (p.comp q) = cellI I p ≫ cellI I q :=
  (word_congr I (Cell.len_comp p q) _ (adm_add p.adm q.adm)).trans (word_comp I _ _ _ _)

/-- Formal 2-cells: identities, vertical composites, whiskerings, the unit and the counit. -/
inductive Term : {a b : Obj.{u}} → Cell a b → Cell a b → Type u
  | id {a b : Obj.{u}} (p : Cell a b) : Term p p
  | comp {a b : Obj.{u}} {p q r : Cell a b} : Term p q → Term q r → Term p r
  | wl {a b c : Obj.{u}} (p : Cell a b) {q q' : Cell b c} : Term q q' →
      Term (p.comp q) (p.comp q')
  | wr {a b c : Obj.{u}} {p p' : Cell a b} : Term p p' → (q : Cell b c) →
      Term (p.comp q) (p'.comp q)
  | unit : Term (Cell.id .plus) (fC.comp gC)
  | counit : Term (gC.comp fC) (Cell.id .minus)

/-- The interpretation of a formal 2-cell. -/
def Term.interp : {a b : Obj.{u}} → {p q : Cell a b} → Term p q → (cellI I p ⟶ cellI I q)
  | _, _, _, _, .id _ => 𝟙 _
  | _, _, _, _, .comp s t => s.interp ≫ t.interp
  | _, _, _, _, .wl p (q := q) (q' := q') s =>
      eqToHom (cellI_comp I p q) ≫ cellI I p ◁ s.interp ≫ eqToHom (cellI_comp I p q').symm
  | _, _, _, _, .wr (p := p) (p' := p') s q =>
      eqToHom (cellI_comp I p q) ≫ s.interp ▷ cellI I q ≫ eqToHom (cellI_comp I p' q).symm
  | _, _, _, _, .unit => I.adj.unit
  | _, _, _, _, .counit => I.adj.counit

end

/-- Two formal 2-cells are identified when they agree under every interpretation of `f ⊣ g` in
a strict 2-category. -/
def termSetoid {a b : Obj.{u}} (p q : Cell a b) : Setoid (Term p q) where
  r s t := ∀ (K : Type u) [Bicategory.{u, u} K] [Bicategory.Strict K] (I : Interp K),
    s.interp I = t.interp I
  iseqv := by
    refine ⟨fun _ _ _ _ _ => rfl, fun h => ?_, fun h h' => ?_⟩
    · intro K _ _ I
      exact (h K I).symm
    · intro K _ _ I
      exact (h K I).trans (h' K I)

/-- The hom-category `Adj(a, b)`: words, and formal 2-cells up to interpretation. -/
instance (a b : Obj.{u}) : Category.{u} (Cell a b) where
  Hom p q := Quotient (termSetoid p q)
  id p := Quotient.mk _ (Term.id p)
  comp X Y := Quotient.map₂ Term.comp (fun s s' hs t t' ht => by
    intro K _ _ I
    simp only [Term.interp, hs K I, ht K I]) X Y
  id_comp X := by
    induction X using Quotient.inductionOn
    refine Quotient.sound ?_
    intro K _ _ I
    simp [Term.interp]
  comp_id X := by
    induction X using Quotient.inductionOn
    refine Quotient.sound ?_
    intro K _ _ I
    simp [Term.interp]
  assoc X Y Z := by
    induction X using Quotient.inductionOn
    induction Y using Quotient.inductionOn
    induction Z using Quotient.inductionOn
    refine Quotient.sound ?_
    intro K _ _ I
    simp [Term.interp]

/-- The class of a formal 2-cell. -/
def Term.cls {a b : Obj.{u}} {p q : Cell a b} (s : Term p q) : p ⟶ q := Quotient.mk _ s

section

variable {K : Type u} [Bicategory.{u, u} K] [Bicategory.Strict K] (I : Interp K)

/-- The interpretation of a 2-cell of `Adj`. -/
def interpQ {a b : Obj.{u}} {p q : Cell a b} (X : p ⟶ q) : cellI I p ⟶ cellI I q :=
  Quotient.lift (s := termSetoid p q) (Term.interp I) (fun _ _ h => h K I) X

@[simp]
theorem interpQ_cls {a b : Obj.{u}} {p q : Cell a b} (s : Term p q) :
    interpQ I s.cls = s.interp I := rfl

@[simp]
theorem interpQ_id {a b : Obj.{u}} (p : Cell a b) : interpQ I (𝟙 p) = 𝟙 _ := rfl

@[simp]
theorem interpQ_comp {a b : Obj.{u}} {p q r : Cell a b} (X : p ⟶ q) (Y : q ⟶ r) :
    interpQ I (X ≫ Y) = interpQ I X ≫ interpQ I Y := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  rfl

@[simp]
theorem interpQ_eqToHom {a b : Obj.{u}} {p q : Cell a b} (e : p = q) :
    interpQ I (eqToHom e) = eqToHom (congrArg (cellI I) e) := by
  subst e
  rfl

end

theorem hom_ext_interp {a b : Obj.{u}} {p q : Cell a b} {X Y : p ⟶ q}
    (h : ∀ (K : Type u) [Bicategory.{u, u} K] [Bicategory.Strict K] (I : Interp K),
      interpQ I X = interpQ I Y) : X = Y := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  exact Quotient.sound h

/-- Horizontal composition of formal 2-cells. -/
def Term.hcomp {a b c : Obj.{u}} {p p' : Cell a b} {q q' : Cell b c} (s : Term p p')
    (t : Term q q') : Term (p.comp q) (p'.comp q') :=
  Term.comp (Term.wr s q) (Term.wl p' t)

/-- The composition functor `Adj(a, b) × Adj(b, c) ⥤ Adj(a, c)`. -/
def compFunctor (a b c : Obj.{u}) : Cell a b × Cell b c ⥤ Cell a c where
  obj x := x.1.comp x.2
  map {x y} st := Quotient.map₂ (sa := termSetoid x.1 y.1) (sb := termSetoid x.2 y.2)
    (sc := termSetoid _ _) Term.hcomp (fun s s' hs t t' ht => by
      intro K _ _ I
      simp only [Term.hcomp, Term.interp, hs K I, ht K I]) st.1 st.2
  map_id x := by
    refine Quotient.sound ?_
    intro K _ _ I
    simp [Term.hcomp, Term.interp]
  map_comp {x y z} st st' := by
    obtain ⟨s, t⟩ := st
    obtain ⟨s', t'⟩ := st'
    induction s using Quotient.inductionOn
    induction t using Quotient.inductionOn
    induction s' using Quotient.inductionOn
    induction t' using Quotient.inductionOn
    refine Quotient.sound ?_
    intro K _ _ I
    simp only [Term.hcomp, Term.interp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, comp_whiskerRight, whiskerLeft_comp]
    rw [whisker_exchange_assoc]

section

variable {K : Type u} [Bicategory.{u, u} K] [Bicategory.Strict K]

/-- The horizontal composite of `s` and `t`, read between 1-cells equal to the composites. -/
def hc {A B C : K} {P P' : A ⟶ B} {Q Q' : B ⟶ C} {X X' : A ⟶ C} (e : X = P ≫ Q)
    (e' : X' = P' ≫ Q') (s : P ⟶ P') (t : Q ⟶ Q') : X ⟶ X' :=
  eqToHom e ≫ (s ▷ Q ≫ P' ◁ t) ≫ eqToHom e'.symm

theorem hc_assoc {A B C D : K} {P P' : A ⟶ B} {Q Q' : B ⟶ C} {R R' : C ⟶ D}
    {PQ PQ' : A ⟶ C} {QR QR' : B ⟶ D} {X X' : A ⟶ D}
    (e₁ : PQ = P ≫ Q) (e₁' : PQ' = P' ≫ Q') (e₂ : QR = Q ≫ R) (e₂' : QR' = Q' ≫ R')
    (e₃ : X = PQ ≫ R) (e₃' : X' = PQ' ≫ R') (e₄ : X = P ≫ QR) (e₄' : X' = P' ≫ QR')
    (s : P ⟶ P') (t : Q ⟶ Q') (w : R ⟶ R') :
    hc e₃ e₃' (hc e₁ e₁' s t) w = hc e₄ e₄' s (hc e₂ e₂' t w) := by
  subst e₁ e₁' e₂ e₂' e₃ e₃'
  simp [hc, Strict.associator_eqToIso]

theorem hc_id_left {A B : K} {P : A ⟶ A} {Q Q' : A ⟶ B} {X X' : A ⟶ B} (eP : P = 𝟙 A)
    (e : X = P ≫ Q) (e' : X' = P ≫ Q') (hX : X = Q) (hX' : X' = Q') (t : Q ⟶ Q') :
    hc e e' (𝟙 P) t = eqToHom hX ≫ t ≫ eqToHom hX'.symm := by
  subst eP hX hX'
  simp [hc, Strict.leftUnitor_eqToIso]

theorem hc_id_right {A B : K} {P P' : A ⟶ B} {Q : B ⟶ B} {X X' : A ⟶ B} (eQ : Q = 𝟙 B)
    (e : X = P ≫ Q) (e' : X' = P' ≫ Q) (hX : X = P) (hX' : X' = P') (s : P ⟶ P') :
    hc e e' s (𝟙 Q) = eqToHom hX ≫ s ≫ eqToHom hX'.symm := by
  subst eQ hX hX'
  simp [hc, Strict.rightUnitor_eqToIso]

end

theorem cellI_id {K : Type u} [Bicategory.{u, u} K] [Bicategory.Strict K] (I : Interp K)
    (a : Obj.{u}) :
    cellI I (Cell.id a) = 𝟙 (I.o a) := by
  cases a <;> rfl

theorem interpQ_compFunctor {K : Type u} [Bicategory.{u, u} K] [Bicategory.Strict K]
    (I : Interp K) {a b c : Obj.{u}} {x y : Cell a b × Cell b c} (st : x ⟶ y) :
    interpQ I ((compFunctor a b c).map st) =
      hc (cellI_comp I x.1 x.2) (cellI_comp I y.1 y.2) (interpQ I st.1) (interpQ I st.2) := by
  obtain ⟨s, t⟩ := st
  induction s using Quotient.inductionOn
  induction t using Quotient.inductionOn
  change (Term.hcomp _ _).interp I = _
  simp [hc, Term.hcomp, Term.interp]
  rfl

theorem interpQ_compFunctor' {K : Type u} [Bicategory.{u, u} K] [Bicategory.Strict K]
    (I : Interp K) {a b c : Obj.{u}} {x y : Cell a b × Cell b c} (st : x ⟶ y)
    {s' : cellI I x.1 ⟶ cellI I y.1} {t' : cellI I x.2 ⟶ cellI I y.2}
    (h₁ : interpQ I st.1 = s') (h₂ : interpQ I st.2 = t') :
    interpQ I ((compFunctor a b c).map st) =
      hc (cellI_comp I x.1 x.2) (cellI_comp I y.1 y.2) s' t' := by
  subst h₁ h₂
  exact interpQ_compFunctor I st

theorem compFunctor_id_left {a b : Obj.{u}} {x y : Cell a b} (X : x ⟶ y) :
    (compFunctor a a b).map (X := (Cell.id a, x)) (Y := (Cell.id a, y)) (𝟙 _, X) =
      𝟙 x ≫ X ≫ 𝟙 y := by
  simp only [Category.id_comp, Category.comp_id]
  apply hom_ext_interp
  intro K _ _ I
  rw [interpQ_compFunctor]
  exact (hc_id_left (cellI_id I a) _ _ rfl rfl _).trans
    (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

theorem compFunctor_id_right {a b : Obj.{u}} {x y : Cell a b} (X : x ⟶ y) :
    (compFunctor a b b).map (X := (x, Cell.id b)) (Y := (y, Cell.id b)) (X, 𝟙 _) =
      𝟙 x ≫ X ≫ 𝟙 y := by
  simp only [Category.id_comp, Category.comp_id]
  apply hom_ext_interp
  intro K _ _ I
  rw [interpQ_compFunctor]
  exact (hc_id_right (cellI_id I b) _ _ rfl rfl _).trans
    (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

theorem compFunctor_assoc {a b c d : Obj.{u}} {x y : Cell a b × Cell b c × Cell c d}
    (X : x ⟶ y) :
    (compFunctor a c d).map (X := (x.1.comp x.2.1, x.2.2)) (Y := (y.1.comp y.2.1, y.2.2))
      ((compFunctor a b c).map (X := (x.1, x.2.1)) (Y := (y.1, y.2.1)) (X.1, X.2.1), X.2.2) =
    𝟙 _ ≫ (compFunctor a b d).map (X := (x.1, x.2.1.comp x.2.2)) (Y := (y.1, y.2.1.comp y.2.2))
      (X.1, (compFunctor b c d).map (X := x.2) (Y := y.2) X.2) ≫ 𝟙 _ := by
  simp only [Category.id_comp, Category.comp_id]
  apply hom_ext_interp
  intro K _ _ I
  refine (interpQ_compFunctor' I _ (interpQ_compFunctor I _) rfl).trans
    ((hc_assoc _ _ (cellI_comp I x.2.1 x.2.2) (cellI_comp I y.2.1 y.2.2) _ _
      (cellI_comp I x.1 (x.2.1.comp x.2.2)) (cellI_comp I y.1 (y.2.1.comp y.2.2)) _ _ _).trans ?_)
  apply Eq.symm
  exact interpQ_compFunctor' I _ rfl (interpQ_compFunctor I _)

open MonoidalCategory in
/-- The free adjunction 2-category: objects `+`, `−`, hom-categories `Cell a b`. -/
instance : EnrichedCategory Cat.{u, u} Obj.{u} where
  Hom a b := Cat.of (Cell a b)
  id a := Functor.toCatHom (C := ↥(𝟙_ Cat.{u, u})) ((Functor.const _).obj (Cell.id a))
  comp a b c := Functor.toCatHom (C := Cell a b × Cell b c) (compFunctor a b c)
  id_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ X => compFunctor_id_left X))
  comp_id _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ X => compFunctor_id_right X))
  assoc _ _ _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ X => compFunctor_assoc X))

section

variable {K : Type u} [Bicategory.{u, u} K] [Bicategory.Strict K] (I : Interp K)

@[simp]
theorem interpQ_comp' {a b : CatEnriched Obj.{u}} {p q r : a ⟶ b} (X : p ⟶ q) (Y : q ⟶ r) :
    interpQ I (X ≫ Y : p ⟶ r) = interpQ I X ≫ interpQ I Y :=
  @interpQ_comp K _ _ I a b p q r X Y

@[simp]
theorem interpQ_id' {a b : CatEnriched Obj.{u}} (p : a ⟶ b) : interpQ I (𝟙 p) = 𝟙 _ := rfl

@[simp]
theorem interpQ_eqToHom' {a b : CatEnriched Obj.{u}} {p q : a ⟶ b} (e : p = q) :
    interpQ I (eqToHom e : p ⟶ q) = eqToHom (congrArg (cellI I) e) :=
  @interpQ_eqToHom K _ _ I a b p q e

theorem interpQ_whiskerLeft {a b c : CatEnriched Obj.{u}} (p : a ⟶ b) {q q' : b ⟶ c}
    (X : q ⟶ q') :
    interpQ I (p ◁ X) = eqToHom (cellI_comp I p q) ≫ cellI I p ◁ interpQ I X ≫
      eqToHom (cellI_comp I p q').symm := by
  refine (interpQ_compFunctor' I (x := (p, q)) (y := (p, q')) (𝟙 p, X) (interpQ_id I p)
    rfl).trans ?_
  simp [hc]
  rfl

theorem interpQ_whiskerRight {a b c : CatEnriched Obj.{u}} {p p' : a ⟶ b} (X : p ⟶ p')
    (q : b ⟶ c) :
    interpQ I (X ▷ q) = eqToHom (cellI_comp I p q) ≫ interpQ I X ▷ cellI I q ≫
      eqToHom (cellI_comp I p' q).symm := by
  refine (interpQ_compFunctor' I (x := (p, q)) (y := (p', q)) (X, 𝟙 q) rfl
    (interpQ_id I q)).trans ?_
  simp [hc]
  rfl

end

/-- The object `+` of the 2-category `CatEnriched Obj`. -/
abbrev pl : CatEnriched Obj.{u} := Obj.plus

/-- The object `−` of the 2-category `CatEnriched Obj`. -/
abbrev mi : CatEnriched Obj.{u} := Obj.minus

/-- The left adjoint `f : + → −` in `CatEnriched Obj`. -/
abbrev fA : pl.{u} ⟶ mi := fC

/-- The right adjoint `g : − → +` in `CatEnriched Obj`. -/
abbrev gA : mi.{u} ⟶ pl := gC

/-- The unit `η : 𝟙 ⟶ f ≫ g` of the walking adjunction. -/
def unitCell : 𝟙 pl.{u} ⟶ fA ≫ gA := Term.unit.cls

/-- The counit `ε : g ≫ f ⟶ 𝟙` of the walking adjunction. -/
def counitCell : gA ≫ fA ⟶ 𝟙 mi.{u} := Term.counit.cls

section

variable {K : Type u} [Bicategory.{u, u} K] [Bicategory.Strict K]

theorem left_triangle_K {x y : K} {l : x ⟶ y} {r : y ⟶ x} (adj : Bicategory.Adjunction l r)
    {A B C D E : x ⟶ y} (e₁ : A = 𝟙 x ≫ l) (e₂ : (l ≫ r) ≫ l = B) (e₃ : B = C)
    (e₄ : C = l ≫ (r ≫ l)) (e₅ : l ≫ 𝟙 y = D) (e₆ : A = E) (e₇ : E = D) :
    (eqToHom e₁ ≫ adj.unit ▷ l ≫ eqToHom e₂) ≫ eqToHom e₃ ≫ eqToHom e₄ ≫
      l ◁ adj.counit ≫
      eqToHom e₅ = eqToHom e₆ ≫ eqToHom e₇ := by
  subst e₁ e₂ e₃ e₅ e₆
  have h := adj.left_triangle
  have h' : leftZigzag adj.unit adj.counit =
      adj.unit ▷ l ≫ (α_ _ _ _).hom ≫ l ◁ adj.counit := by
    bicategory
  rw [h', Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] at h
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans] at h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [h]

theorem right_triangle_K {x y : K} {l : x ⟶ y} {r : y ⟶ x} (adj : Bicategory.Adjunction l r)
    {A B C D E : y ⟶ x} (e₁ : A = r ≫ 𝟙 x) (e₂ : r ≫ (l ≫ r) = B) (e₃ : B = C)
    (e₄ : C = (r ≫ l) ≫ r) (e₅ : 𝟙 y ≫ r = D) (e₆ : A = E) (e₇ : E = D) :
    (eqToHom e₁ ≫ r ◁ adj.unit ≫ eqToHom e₂) ≫ eqToHom e₃ ≫ eqToHom e₄ ≫
      adj.counit ▷ r ≫
      eqToHom e₅ = eqToHom e₆ ≫ eqToHom e₇ := by
  subst e₁ e₂ e₃ e₅ e₆
  have h := adj.right_triangle
  have h' : rightZigzag adj.unit adj.counit =
      r ◁ adj.unit ≫ (α_ _ _ _).inv ≫ adj.counit ▷ r := by
    bicategory
  rw [h', Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] at h
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans] at h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [h]

end

theorem left_triangle :
    leftZigzag unitCell.{u} counitCell = (λ_ _).hom ≫ (ρ_ _).inv := by
  have h : leftZigzag unitCell.{u} counitCell =
      unitCell ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ counitCell := by
    bicategory
  rw [h]
  apply hom_ext_interp
  intro K _ _ I
  simp only [interpQ_comp', Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, interpQ_eqToHom', interpQ_whiskerLeft,
    interpQ_whiskerRight]
  exact left_triangle_K I.adj _ _ _ _ _ _ _

theorem right_triangle :
    rightZigzag unitCell.{u} counitCell = (ρ_ _).hom ≫ (λ_ _).inv := by
  have h : rightZigzag unitCell.{u} counitCell =
      _ ◁ unitCell ≫ (α_ _ _ _).inv ≫ counitCell ▷ _ := by
    bicategory
  rw [h]
  apply hom_ext_interp
  intro K _ _ I
  simp only [interpQ_comp', Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, interpQ_eqToHom', interpQ_whiskerLeft,
    interpQ_whiskerRight]
  exact right_triangle_K I.adj _ _ _ _ _ _ _

/-- The adjunction `f ⊣ g` of the walking adjunction. -/
def walkingAdjunction : Bicategory.Adjunction fA.{u} gA :=
  ⟨unitCell, counitCell, left_triangle, right_triangle⟩

section

variable {K : Type u} [Bicategory.{u, u} K] [Bicategory.Strict K]

/-- The strict 2-functor out of the walking adjunction interpreting `f ⊣ g` as `I`. -/
def liftI (I : Interp K) : StrictPseudofunctor (CatEnriched Obj.{u}) K :=
  StrictPseudofunctor.mk''
    { obj := I.o
      map := fun p => cellI I p
      map₂ := fun X => interpQ I X
      map₂_id := fun p => interpQ_id' I p
      map₂_comp := fun X Y => interpQ_comp' I X Y
      map_id := fun a => cellI_id I a
      map_comp := fun p q => cellI_comp I p q
      map₂_whisker_left := fun p _ _ X => interpQ_whiskerLeft I p X
      map₂_whisker_right := fun X q => interpQ_whiskerRight I X q }

/-- The adjunction `F f ⊣ F g` of a strict 2-functor out of the walking adjunction. -/
abbrev ofFunctor (F : StrictPseudofunctor (CatEnriched Obj.{u}) K) : Interp K :=
  ⟨F.obj, F.map fA, F.map gA, F.mapAdjunction walkingAdjunction⟩

/-- An object of `Obj` as an object of `CatEnriched Obj`. -/
abbrev ce (a : Obj.{u}) : CatEnriched Obj.{u} := a

/-- A word as a 1-cell of `CatEnriched Obj`. -/
def c1 {a b : Obj.{u}} (p : Cell a b) :
    @Quiver.Hom (CatEnriched Obj.{u})
      (Bicategory.toCategoryStruct (B := CatEnriched Obj.{u})).toQuiver
      (ce a) (ce b) :=
  p

/-- A 2-cell of `Adj` as a 2-cell of `CatEnriched Obj`. -/
def c2 {a b : Obj.{u}} {p q : Cell a b} (X : p ⟶ q) : c1 p ⟶ c1 q := X

omit [Bicategory.Strict K] in
theorem map_eq (F : StrictPseudofunctor (CatEnriched Obj.{u}) K) (n : ℕ) :
    ∀ {a b : Obj.{u}} (p : Cell a b) (h : p.len = n),
      F.map (c1 p) = word (ofFunctor F) a b n (h ▸ p.adm) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b p h
    rcases n with _ | _ | m
    · obtain rfl := adm_zero (h ▸ p.adm)
      obtain rfl : p = Cell.id a := Cell.ext_len h
      refine (F.map_id (a : CatEnriched Obj.{u})).trans ?_
      cases a <;> rfl
    · cases a <;> cases b
      · exact absurd (h ▸ p.adm) (by simp [Adm])
      · obtain rfl : p = fC := Cell.ext_len h
        rfl
      · obtain rfl : p = gC := Cell.ext_len h
        rfl
      · exact absurd (h ▸ p.adm) (by simp [Adm])
    · have hp : Adm a b (m + 1 + 1) := h ▸ p.adm
      cases a
      · let q : Cell.{u} .minus b :=
          ⟨fun k => k + (m + 1), m + 1, adm_plus_succ hp, fun _ => rfl⟩
        obtain rfl : p = fC.comp q := Cell.ext_len (by
          rw [h, Cell.len_comp]
          show m + 1 + 1 = (0 + 1) + (0 + (m + 1))
          omega)
        refine (F.map_comp (c1 fC) (c1 q)).trans ?_
        rw [ih (m + 1) (by omega) q (Nat.zero_add (m + 1))]
        cases b <;> rfl
      · let q : Cell.{u} .plus b :=
          ⟨fun k => k + (m + 1), m + 1, adm_minus_succ hp, fun _ => rfl⟩
        obtain rfl : p = gC.comp q := Cell.ext_len (by
          rw [h, Cell.len_comp]
          show m + 1 + 1 = (0 + 1) + (0 + (m + 1))
          omega)
        refine (F.map_comp (c1 gC) (c1 q)).trans ?_
        rw [ih (m + 1) (by omega) q (Nat.zero_add (m + 1))]
        cases b <;> rfl

theorem map_eq' (F : StrictPseudofunctor (CatEnriched Obj.{u}) K) {a b : Obj.{u}}
    (p : Cell a b) : F.map (c1 p) = cellI (ofFunctor F) p :=
  map_eq F _ p rfl

theorem whiskerLeft_transport {A B C : K} {P P' : A ⟶ B} {Q Q' Q₁ Q₁' : B ⟶ C} (e : P = P')
    (h : Q = Q₁) (h' : Q' = Q₁') (Z : Q₁ ⟶ Q₁') :
    P ◁ (eqToHom h ≫ Z ≫ eqToHom h'.symm) =
      eqToHom (by rw [e, h]) ≫ P' ◁ Z ≫ eqToHom (by rw [e, h']) := by
  subst e h h'
  simp

theorem whiskerRight_transport {A B C : K} {P P' P₁ P₁' : A ⟶ B} {Q Q' : B ⟶ C} (e : Q = Q')
    (h : P = P₁) (h' : P' = P₁') (Z : P₁ ⟶ P₁') :
    (eqToHom h ≫ Z ≫ eqToHom h'.symm) ▷ Q =
      eqToHom (by rw [e, h]) ≫ Z ▷ Q' ≫ eqToHom (by rw [e, h']) := by
  subst e h h'
  simp

theorem eqToHom_sandwich {A B : K} {P P₁ Q Q₁ : A ⟶ B} (X : P ⟶ Q) (h₁ : P = P₁)
    (h₂ : P₁ = P) (h₃ : Q = Q₁) (h₄ : Q₁ = Q) :
    X = eqToHom h₁ ≫ (eqToHom h₂ ≫ X ≫ eqToHom h₃) ≫ eqToHom h₄ := by
  subst h₁ h₃
  simp

omit [Bicategory.Strict K] in
theorem wl_cls {a b c : Obj.{u}} (p : Cell a b) {q q' : Cell b c} (s : Term q q') :
    c2 (Term.wl p s).cls = c1 p ◁ c2 s.cls := by
  apply hom_ext_interp
  intro K _ _ I
  exact (interpQ_whiskerLeft I (c1 p) (c2 s.cls)).symm

omit [Bicategory.Strict K] in
theorem wr_cls {a b c : Obj.{u}} {p p' : Cell a b} (s : Term p p') (q : Cell b c) :
    c2 (Term.wr s q).cls = c2 s.cls ▷ c1 q := by
  apply hom_ext_interp
  intro K _ _ I
  exact (interpQ_whiskerRight I (c2 s.cls) (c1 q)).symm

theorem map₂_term (F : StrictPseudofunctor (CatEnriched Obj.{u}) K) {a b : Obj.{u}}
    {p q : Cell a b} (s : Term p q) :
    F.map₂ (c2 s.cls) = eqToHom (map_eq' F p) ≫ interpQ (ofFunctor F) s.cls ≫
      eqToHom (map_eq' F q).symm := by
  induction s with
  | id p =>
    refine (F.map₂_id (c1 p)).trans ?_
    simp [Term.interp]
  | comp s t ihs iht =>
    refine (F.map₂_comp (c2 s.cls) (c2 t.cls)).trans ?_
    rw [ihs, iht]
    simp [Term.interp]
  | wl p s ih =>
    rw [wl_cls]
    refine (F.map₂_whisker_left (c1 p) (c2 s.cls)).trans ?_
    rw [ih, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso,
      whiskerLeft_transport (map_eq' F p) (map_eq' F _) (map_eq' F _)]
    simp [Term.interp]
    rfl
  | wr s q ih =>
    rw [wr_cls]
    refine (F.map₂_whisker_right (c2 s.cls) (c1 q)).trans ?_
    rw [ih, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso,
      whiskerRight_transport (map_eq' F q) (map_eq' F _) (map_eq' F _)]
    simp [Term.interp]
    rfl
  | unit =>
    change F.map₂ walkingAdjunction.unit =
      eqToHom _ ≫ (F.mapAdjunction walkingAdjunction).unit ≫ eqToHom _
    rw [StrictPseudofunctor.mapAdjunction_unit']
    exact eqToHom_sandwich _ _ _ _ _
  | counit =>
    change F.map₂ walkingAdjunction.counit =
      eqToHom _ ≫ (F.mapAdjunction walkingAdjunction).counit ≫ eqToHom _
    rw [StrictPseudofunctor.mapAdjunction_counit']
    exact eqToHom_sandwich _ _ _ _ _

theorem map₂_eq (F : StrictPseudofunctor (CatEnriched Obj.{u}) K) {a b : Obj.{u}}
    {p q : Cell a b} (X : c1 p ⟶ c1 q) :
    F.map₂ X = eqToHom (map_eq' F p) ≫ interpQ (ofFunctor F) X ≫
      eqToHom (map_eq' F q).symm := by
  induction X using Quotient.inductionOn with
  | h s => exact map₂_term F s

end

theorem prelax_ext {B C : Type*} [Bicategory B] [Bicategory C] {F G : PrelaxFunctor B C}
    (h₀ : F.obj = G.obj) (h₁ : ∀ {a b : B} (p : a ⟶ b), HEq (F.map p) (G.map p))
    (h₂ : ∀ {a b : B} {p q : a ⟶ b} (X : p ⟶ q), HEq (F.map₂ X) (G.map₂ X)) :
    F = G := by
  rcases F with ⟨⟨⟨o, m⟩, m₂⟩, _, _⟩
  rcases G with ⟨⟨⟨o', m'⟩, m₂'⟩, _, _⟩
  dsimp only at h₀ h₁ h₂
  subst h₀
  obtain rfl : @m = @m' := by
    funext a b p
    exact eq_of_heq (h₁ p)
  obtain rfl : @m₂ = @m₂' := by
    funext a b p q X
    exact eq_of_heq (h₂ X)
  rfl

theorem strict_ext {B C : Type*} [Bicategory B] [Bicategory C] {F G : StrictPseudofunctor B C}
    (h : F.toPrelaxFunctor = G.toPrelaxFunctor) : F = G := by
  rcases F with ⟨⟨⟨F₀, Fi, Fc, _, _, _, _, _⟩, _, hFi⟩, _, hFc⟩
  rcases G with ⟨⟨⟨G₀, Gi, Gc, _, _, _, _, _⟩, _, hGi⟩, _, hGc⟩
  dsimp only at h
  subst h
  obtain rfl : Fi = Gi := funext fun a => (hFi a).trans (hGi a).symm
  obtain rfl : @Fc = @Gc := by
    funext a b c f g
    exact (hFc f g).trans (hGc f g).symm
  rfl

section

variable {K : Type u} [Bicategory.{u, u} K] [Bicategory.Strict K]

theorem eq_lift (F : StrictPseudofunctor (CatEnriched Obj.{u}) K) :
    F = liftI (ofFunctor F) := by
  refine strict_ext (prelax_ext rfl (fun p => heq_of_eq (map_eq' F p)) (fun {a b p q} X => ?_))
  exact (conj_eqToHom_iff_heq _ _ (map_eq' F p) (map_eq' F q)).mp (map₂_eq F X)

theorem eqToHom_conj_self {A B : K} {P Q : A ⟶ B} (X : P ⟶ Q) (h₁ : P = P) (h₂ : Q = Q) :
    eqToHom h₁ ≫ X ≫ eqToHom h₂ = X := by
  simp

theorem adj_ext {x y : K} {l : x ⟶ y} {r : y ⟶ x} {A A' : Bicategory.Adjunction l r}
    (h₁ : A.unit = A'.unit) (h₂ : A.counit = A'.counit) : A = A' := by
  rcases A with ⟨u, c, _, _⟩
  rcases A' with ⟨u', c', _, _⟩
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

theorem ofFunctor_liftI (I : Interp K) : ofFunctor (liftI I) = I := by
  obtain ⟨o, l, r, adj⟩ := I
  change Interp.mk o l r ((liftI (Interp.mk o l r adj)).mapAdjunction walkingAdjunction) =
    Interp.mk o l r adj
  congr 1
  apply adj_ext
  · rw [StrictPseudofunctor.mapAdjunction_unit']
    exact eqToHom_conj_self _ _ _
  · rw [StrictPseudofunctor.mapAdjunction_counit']
    exact eqToHom_conj_self _ _ _

/-- The images of `+` and `−` of an adjunction datum. -/
def objOf (t : Σ (x y : K) (l : x ⟶ y) (r : y ⟶ x), Bicategory.Adjunction l r) : Obj.{u} → K
  | .plus => t.1
  | .minus => t.2.1

/-- An adjunction datum as an interpretation. -/
def toInterp (t : Σ (x y : K) (l : x ⟶ y) (r : y ⟶ x), Bicategory.Adjunction l r) : Interp K :=
  ⟨objOf t, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

theorem toInterp_ofFunctor (F : StrictPseudofunctor (CatEnriched Obj.{u}) K) :
    toInterp ⟨F.obj pl, F.obj mi, F.map fA, F.map gA, F.mapAdjunction walkingAdjunction⟩ =
      ofFunctor F := by
  change Interp.mk (objOf _) _ _ _ = Interp.mk F.obj _ _ _
  congr 1
  funext a
  cases a <;> rfl

end

/-- Freeness of the walking adjunction: strict 2-functors out of it are the adjunctions. -/
theorem universal (K : Type u) [Bicategory.{u, u} K] [Bicategory.Strict K] :
    Function.Bijective fun F : StrictPseudofunctor (CatEnriched Obj.{u}) K =>
      (⟨F.obj pl, F.obj mi, F.map fA, F.map gA, F.mapAdjunction walkingAdjunction⟩ :
        Σ (x y : K) (l : x ⟶ y) (r : y ⟶ x), Bicategory.Adjunction l r) := by
  constructor
  · intro F G h
    have h' := congrArg toInterp h
    simp only [toInterp_ofFunctor] at h'
    rw [eq_lift F, eq_lift G, h']
  · intro t
    refine ⟨liftI (toInterp t), ?_⟩
    obtain ⟨x, y, l, r, adj⟩ := t
    have h := ofFunctor_liftI (toInterp ⟨x, y, l, r, adj⟩)
    have h₄ := (Interp.mk.inj h).2.2.2
    exact congrArg (fun A => (⟨x, y, l, r, A⟩ :
      Σ (x y : K) (l : x ⟶ y) (r : y ⟶ x), Bicategory.Adjunction l r)) (eq_of_heq h₄)

/-- **Model.** The free adjunction 2-category of Schanuel–Street, the walking adjunction
`Adj`: objects `+`, `−`; 1-cells the alternating words in `f : + → −`, `g : − → +`;
2-cells generated by the unit and counit modulo the triangle identities; with its universal
property (strict 2-functors out of `Adj` are the adjunctions in the target). -/
def freeAdjunction : CategoryTheory.FreeAdjunction Obj.{u} where
  plus := pl
  minus := mi
  left := fA
  right := gA
  adj := walkingAdjunction
  universal K _ _ := universal K

end QT.Witnesses.AlgebraicTopology.SimplicialCategory.FreeAdjunction

