import Canon.Other.Proofs.Lemmas.QuantumInvariant.CutClosureTrace

/-!
# Additivity in the colour of a component

The weighted trace of a closed braid word is additive along short exact sequences of the module
on one component: the splitting of each strand of the component into a submodule and a quotient
gives a block-triangular action, whose mixed blocks do not meet the diagonal.

## Main results

* `Canon.UnrolledWeightModule.closedMap_natural`
* `Canon.UnrolledWeightModule.closedTrace_add`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open ADO UnrolledQuantumGroup BraidWord

variable {r : ℕ} [r.AtLeastTwo] {κ ι : Type} {V V' V'' : κ → UnrolledWeightModule r}

/-- A morphism commutes with the pivot. -/
theorem pivotMap_natural {X Y : UnrolledWeightModule r} (f : X ⟶ Y) :
    linearMap f ∘ₗ pivotMap X = pivotMap Y ∘ₗ linearMap f :=
  LinearMap.ext fun x => FinDimModule.comm_apply f.hom _ x

/-- Maps of labels that are pulled back along new labels. -/
theorem lineMap_relabel (φ : ∀ k, (V k).obj →ₗ[ℂ] (V' k).obj) (g : ι → κ) :
    ∀ {m : ℕ} (c : Fin m → ι),
      lineMap (V := V ∘ g) (V' := V' ∘ g) (fun x => φ (g x)) c = lineMap φ (g ∘ c)
  | 0, _ => rfl
  | _ + 1, c => congrArg (TensorProduct.map (φ (g (c 0)))) (lineMap_relabel φ g (Fin.tail c))

/-- A line of maps that vanishes at one label of the line vanishes. -/
theorem lineMap_eq_zero (φ : ∀ k, (V k).obj →ₗ[ℂ] (V' k).obj) : ∀ {m : ℕ} (c : Fin m → κ)
    (a : Fin m) (_ : φ (c a) = 0), lineMap φ c = 0
  | m + 1, c, a, h => by
    induction a using Fin.cases with
    | zero =>
      show TensorProduct.map (φ (c 0)) _ = 0
      rw [h]
      exact TensorProduct.map_zero_left _
    | succ a =>
      show TensorProduct.map _ (lineMap φ (Fin.tail c)) = 0
      rw [lineMap_eq_zero φ (Fin.tail c) a h]
      exact TensorProduct.map_zero_right _

/-- The tensor product of two sums of maps. -/
theorem map_sum_sum {A B A' B' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B'] [Module ℂ B'] {J J' : Type*}
    [Fintype J] [Fintype J'] (g : J → A →ₗ[ℂ] A') (h : J' → B →ₗ[ℂ] B') :
    TensorProduct.map (∑ b, g b) (∑ S, h S) = ∑ b, ∑ S, TensorProduct.map (g b) (h S) :=
  TensorProduct.ext' fun u y => by
    simp only [TensorProduct.map_tmul, LinearMap.sum_apply, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun b _ => TensorProduct.tmul_sum _ _ _

/-- A line of sums of two maps is the sum, over the choices of one of them at each place. -/
theorem lineMap_sum (f : ∀ k, Bool → (V k).obj →ₗ[ℂ] (V' k).obj) :
    ∀ {m : ℕ} (c : Fin m → κ),
      lineMap (fun k => ∑ b, f k b) c = ∑ S : Fin m → Bool,
        lineMap (V := V ∘ Prod.fst) (V' := V' ∘ Prod.fst) (fun x => f x.1 x.2)
          (fun a => (c a, S a))
  | 0, c => by
    rw [Fintype.sum_unique]
    rfl
  | m + 1, c => by
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type]
    show TensorProduct.map (∑ b, f (c 0) b) (lineMap _ (Fin.tail c)) = _
    rw [lineMap_sum f (Fin.tail c)]
    exact (map_sum_sum _ _).trans rfl

/-- The pivot on the uncut strands commutes with lines of morphisms. -/
theorem cutWeight_natural (φ : ∀ k, V k ⟶ V' k) {n : ℕ} (c : Fin (n + 1) → κ) :
    cutWeight V' c ∘ₗ lineMap (fun k => linearMap (φ k)) c =
      lineMap (fun k => linearMap (φ k)) c ∘ₗ cutWeight V c := by
  refine LinearMap.ext fun z => ?_
  induction z using endsVec_cons_induction with
  | h0 => exact (map_zero _).trans (map_zero _).symm
  | hadd y z hy hz =>
    exact (map_add _ y z).trans ((congrArg₂ (· + ·) hy hz).trans (map_add _ y z).symm)
  | hcons u y =>
    refine congrArg (consVec (a := (V' (c 0), true)) (linearMap (φ (c 0)) u)) ?_
    have h := (lineMap_comp (fun k => linearMap (φ k)) (fun k => pivotMap (V' k))
        (Fin.tail c)).trans
      ((congrArg (lineMap · (Fin.tail c)) (funext fun k => (pivotMap_natural (φ k)).symm)).trans
        (lineMap_comp (fun k => pivotMap (V k)) (fun k => linearMap (φ k)) (Fin.tail c)).symm)
    exact LinearMap.congr_fun h y

/-- Lines of maps commute with transport along equal labels. -/
theorem castVec_comp_lineMap (φ : ∀ k, (V k).obj →ₗ[ℂ] (V' k).obj) {m : ℕ} {c d : Fin m → κ}
    (e : c = d) :
    castVec (congrArg upEnds (congrArg (V' ∘ ·) e)) ∘ₗ lineMap φ c =
      lineMap φ d ∘ₗ castVec (congrArg upEnds (congrArg (V ∘ ·) e)) := by
  subst e; rfl

/-- Transports compose. -/
theorem castVec_comp_castVec {s t u : List (TangleEnd (UnrolledWeightModule r))}
    (h : s = t) (h' : t = u) : castVec h' ∘ₗ castVec h = castVec (h.trans h') := by
  subst h; subst h'; rfl

/-- A closed word is natural in the labels. -/
theorem closedMap_natural (φ : ∀ k, V k ⟶ V' k) {n : ℕ} (w : BraidWord (n + 1))
    (c : Fin (n + 1) → κ) (hw : topColours c w = c) :
    closedMap V' w c hw ∘ₗ lineMap (fun k => linearMap (φ k)) c =
      lineMap (fun k => linearMap (φ k)) c ∘ₗ closedMap V w c hw := by
  rw [closedMap, closedMap, LinearMap.comp_assoc, wordMap_natural φ w c, ← LinearMap.comp_assoc,
    castVec_comp_lineMap (fun k => linearMap (φ k)) hw, LinearMap.comp_assoc]

/-- A word does not see more about the labels than their modules. -/
theorem wordMap_relabel (V : κ → UnrolledWeightModule r) (g : ι → κ) {n : ℕ} :
    ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → ι),
      wordMap V w (g ∘ c) =
        castVec (congrArg upEnds (congrArg (V ∘ ·) (topColours_comp g w c).symm)) ∘ₗ
          wordMap (V ∘ g) w c
  | [], _ => rfl
  | l :: w, c =>
    (congrArg (· ∘ₗ letterMap (V ∘ g) c l) (wordMap_relabel V g w (coloursAbove c l.1))).trans
      (LinearMap.comp_assoc _ _ _)

/-- The labels on top are those at the bottom, permuted. -/
theorem exists_perm_topColours {n : ℕ} : ∀ w : BraidWord (n + 1),
    ∃ π : Equiv.Perm (Fin (n + 1)), ∀ {α : Type} (c : Fin (n + 1) → α), topColours c w = c ∘ π
  | [] => ⟨1, fun _ => rfl⟩
  | l :: w => by
    obtain ⟨π, h⟩ := exists_perm_topColours w
    exact ⟨π.trans (Equiv.swap l.1.castSucc l.1.succ), fun c => h _⟩

/-- The weighted trace of a closed word. -/
def closedTrace (V : κ → UnrolledWeightModule r) {n : ℕ} (w : BraidWord (n + 1))
    (c : Fin (n + 1) → κ) (hw : topColours c w = c) : ℂ :=
  LinearMap.trace ℂ (EndsVec (upEnds (V ∘ c))) (closedMap V w c hw ∘ₗ cutWeight V c)

/-- A submodule at every label, split off, gives the weighted trace of the submodules. -/
theorem trace_comp_inclusion {n : ℕ} (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ)
    (hw : topColours c w = c) (φ : ∀ k, V' k ⟶ V k) (ρ : ∀ k, (V k).obj →ₗ[ℂ] (V' k).obj)
    (h : ∀ k, ρ k ∘ₗ linearMap (φ k) = LinearMap.id) :
    LinearMap.trace ℂ (EndsVec (upEnds (V ∘ c))) (closedMap V w c hw ∘ₗ cutWeight V c ∘ₗ
      lineMap (fun k => linearMap (φ k) ∘ₗ ρ k) c) = closedTrace V' w c hw := by
  rw [← lineMap_comp ρ (fun k => linearMap (φ k)) c, ← LinearMap.comp_assoc (lineMap ρ c),
    cutWeight_natural φ c, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    closedMap_natural φ w c hw, LinearMap.comp_assoc, LinearMap.comp_assoc,
    LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.comp_assoc, lineMap_comp]
  simp only [h, lineMap_id, LinearMap.comp_id]
  rfl

/-- Isomorphic modules at every label give the same weighted trace. -/
theorem closedTrace_iso (i : ∀ k, V k ≅ V' k) {n : ℕ} (w : BraidWord (n + 1))
    (c : Fin (n + 1) → κ) (hw : topColours c w = c) :
    closedTrace V w c hw = closedTrace V' w c hw := by
  rw [← trace_comp_inclusion w c hw (fun k => (i k).inv) (fun k => linearMap (i k).hom)
    fun k => congrArg linearMap (i k).inv_hom_id, closedTrace]
  have e : (fun k => linearMap (i k).inv ∘ₗ linearMap (i k).hom) = fun k => LinearMap.id :=
    funext fun k => congrArg linearMap (i k).hom_inv_id
  rw [e, lineMap_id, LinearMap.comp_id]

/-- The weighted trace does not see more about the labels than their modules. -/
theorem closedTrace_relabel (W : κ → UnrolledWeightModule r) (g : ι → κ) {n : ℕ}
    (w : BraidWord (n + 1)) (c : Fin (n + 1) → ι) (hc : topColours c w = c)
    (hgc : topColours (g ∘ c) w = g ∘ c) :
    closedTrace W w (g ∘ c) hgc = closedTrace (W ∘ g) w c hc := by
  refine congrArg (LinearMap.trace ℂ _) (congrArg₂ (· ∘ₗ ·) ?_ ?_)
  · rw [closedMap, wordMap_relabel W g w c, ← LinearMap.comp_assoc, castVec_comp_castVec]
    rfl
  · exact congrArg (TensorProduct.map LinearMap.id)
      (lineMap_relabel (fun k => pivotMap (W k)) g (Fin.tail c)).symm

/-- A quotient at every label, split off, gives the weighted trace of the quotients. -/
theorem trace_comp_projection {n : ℕ} (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ)
    (hw : topColours c w = c) (φ : ∀ k, V k ⟶ V'' k) (s : ∀ k, (V'' k).obj →ₗ[ℂ] (V k).obj)
    (h : ∀ k, linearMap (φ k) ∘ₗ s k = LinearMap.id) :
    LinearMap.trace ℂ (EndsVec (upEnds (V ∘ c))) (closedMap V w c hw ∘ₗ cutWeight V c ∘ₗ
      lineMap (fun k => s k ∘ₗ linearMap (φ k)) c) = closedTrace V'' w c hw := by
  rw [← lineMap_comp (fun k => linearMap (φ k)) s c, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    ← closedMap_natural φ w c hw, LinearMap.comp_assoc (cutWeight V c), ← cutWeight_natural φ c,
    LinearMap.comp_assoc, LinearMap.comp_assoc, lineMap_comp]
  simp only [h, lineMap_id, LinearMap.comp_id]
  rfl

/-- The module of a strand marked for the submodule or not. -/
def markedModule (V' V : κ → UnrolledWeightModule r) : κ × Bool → UnrolledWeightModule r
  | (k, true) => V' k
  | (k, false) => V k

/-- The inclusion at the marked strands. -/
def markedInclusion (φ : ∀ k, V' k ⟶ V k) : ∀ x : κ × Bool, markedModule V' V x ⟶ V x.1
  | (k, true) => φ k
  | (k, false) => 𝟙 (V k)

/-- Projection at the marked strands, a complementary operator at the others. -/
def markedRetraction (ρ : ∀ k, (V k).obj →ₗ[ℂ] (V' k).obj)
    (q : ∀ k, (V k).obj →ₗ[ℂ] (V k).obj) :
    ∀ x : κ × Bool, (V x.1).obj →ₗ[ℂ] (markedModule V' V x).obj
  | (k, true) => ρ k
  | (k, false) => q k

/-- A mixed splitting that the word does not fix has no trace. -/
theorem trace_comp_marked_eq_zero {n : ℕ} (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ)
    (hw : topColours c w = c) (φ : ∀ k, V' k ⟶ V k) (ρ : ∀ k, (V k).obj →ₗ[ℂ] (V' k).obj)
    (q : ∀ k, (V k).obj →ₗ[ℂ] (V k).obj) (hq : ∀ k, q k ∘ₗ linearMap (φ k) = 0)
    (S : Fin (n + 1) → Bool) (hS : topColours S w ≠ S) :
    LinearMap.trace ℂ (EndsVec (upEnds (V ∘ c))) (closedMap V w c hw ∘ₗ cutWeight V c ∘ₗ
      lineMap (V := V ∘ Prod.fst) (V' := V ∘ Prod.fst)
        (fun x => linearMap (markedInclusion φ x) ∘ₗ markedRetraction ρ q x)
        (fun a => (c a, S a))) = 0 := by
  obtain ⟨π, hπ⟩ := exists_perm_topColours w
  set S' := topColours S w with hS'
  obtain ⟨a, ha, ha'⟩ : ∃ a, S' a = true ∧ S a = false := by
    by_contra hne
    push Not at hne
    refine hS (funext fun a => ?_)
    have key : ∀ a, (S' a).toNat ≤ (S a).toNat := fun a => by
      cases e : S' a
      · simp
      · simp [hne a e]
    have hsum : ∑ a, (S' a).toNat = ∑ a, (S a).toNat := by
      rw [hS', hπ]
      exact Equiv.sum_comp π fun a => (S a).toNat
    have := (Finset.sum_eq_sum_iff_of_le fun a _ => key a).1 hsum a (Finset.mem_univ a)
    revert this
    cases S' a <;> cases S a <;> simp
  let c' : Fin (n + 1) → κ × Bool := fun a => (c a, S a)
  let d' : Fin (n + 1) → κ × Bool := fun a => (c a, S' a)
  have htop : topColours c' w = d' := by
    funext a
    rw [hπ]
    exact Prod.ext (congrFun ((hπ c).symm.trans hw) a) (congrFun (hπ S).symm a)
  let I := fun x => linearMap (markedInclusion φ x)
  let U := markedModule V' V
  have hT : closedMap V w c hw ∘ₗ lineMap (V := U) (V' := V ∘ Prod.fst) I c' =
      lineMap (V := U) (V' := V ∘ Prod.fst) I d' ∘ₗ
        castVec (congrArg upEnds (congrArg (U ∘ ·) htop)) ∘ₗ wordMap U w c' := by
    have e : closedMap V w c hw = castVec (congrArg upEnds (congrArg ((V ∘ Prod.fst) ∘ ·) htop)) ∘ₗ
        wordMap (V ∘ Prod.fst) w c' := by
      show castVec _ ∘ₗ wordMap V w (Prod.fst ∘ c') = _
      rw [wordMap_relabel V Prod.fst w c', ← LinearMap.comp_assoc]
      exact congrArg (· ∘ₗ wordMap (V ∘ Prod.fst) w c') (castVec_comp_castVec _ _)
    rw [e, LinearMap.comp_assoc, wordMap_natural (V := U) (V' := V ∘ Prod.fst) (markedInclusion φ) w
        c', ← LinearMap.comp_assoc,
      castVec_comp_lineMap I htop, LinearMap.comp_assoc]
  have hG : cutWeight V c ∘ₗ lineMap (V := U) (V' := V ∘ Prod.fst) I c' =
      lineMap (V := U) (V' := V ∘ Prod.fst) I c' ∘ₗ cutWeight U c' := by
    refine Eq.trans (congrArg (· ∘ₗ _) ?_) (cutWeight_natural (markedInclusion φ) c')
    exact congrArg (TensorProduct.map LinearMap.id)
      (lineMap_relabel (fun k => pivotMap (V k)) Prod.fst (Fin.tail c')).symm
  have hX : lineMap (V := V ∘ Prod.fst) (V' := U) (markedRetraction ρ q) c' ∘ₗ
      lineMap (V := U) (V' := V ∘ Prod.fst) I d' = 0 := by
    let g₁ : κ × (Bool × Bool) → κ × Bool := fun x => (x.1, x.2.1)
    let g₂ : κ × (Bool × Bool) → κ × Bool := fun x => (x.1, x.2.2)
    let c₃ : Fin (n + 1) → κ × (Bool × Bool) := fun a => (c a, S a, S' a)
    have e₁ := lineMap_relabel (V := V ∘ Prod.fst) (V' := U) (markedRetraction ρ q) g₁ c₃
    have e₂ := lineMap_relabel (V := U) (V' := V ∘ Prod.fst) I g₂ c₃
    refine (congrArg₂ (· ∘ₗ ·) e₁.symm e₂.symm).trans ((lineMap_comp _ _ c₃).trans ?_)
    refine lineMap_eq_zero _ c₃ a ?_
    show markedRetraction ρ q (c a, S a) ∘ₗ linearMap (markedInclusion φ (c a, S' a)) = 0
    rw [ha, ha']
    exact hq (c a)
  rw [← lineMap_comp (markedRetraction ρ q) I c', ← LinearMap.comp_assoc (lineMap _ c'), hG,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hT, LinearMap.comp_assoc,
    LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc, hX]
  simp

/-- **The weighted trace is additive in the module of one component.** -/
theorem closedTrace_add {n : ℕ} (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ)
    (hw : topColours c w = c) (k₀ : κ) (hk₀ : ∃ a, c a = k₀)
    (hcycle : ∀ S : Fin (n + 1) → Bool, (∀ a, c a ≠ k₀ → S a = true) → topColours S w = S →
      ∀ a b, c a = k₀ → c b = k₀ → S a = S b)
    (φ : ∀ k, V' k ⟶ V k) (ψ : ∀ k, V k ⟶ V'' k) (ρ : ∀ k, (V k).obj →ₗ[ℂ] (V' k).obj)
    (s : ∀ k, (V'' k).obj →ₗ[ℂ] (V k).obj) (hρ : ∀ k, ρ k ∘ₗ linearMap (φ k) = LinearMap.id)
    (hs : ∀ k, linearMap (ψ k) ∘ₗ s k = LinearMap.id)
    (hφψ : linearMap (ψ k₀) ∘ₗ linearMap (φ k₀) = 0)
    (hone : linearMap (φ k₀) ∘ₗ ρ k₀ + s k₀ ∘ₗ linearMap (ψ k₀) = LinearMap.id)
    (hother : ∀ k, k ≠ k₀ → linearMap (φ k) ∘ₗ ρ k = LinearMap.id ∧
      s k ∘ₗ linearMap (ψ k) = LinearMap.id) :
    closedTrace V w c hw = closedTrace V' w c hw + closedTrace V'' w c hw := by
  classical
  let q : ∀ k, (V k).obj →ₗ[ℂ] (V k).obj := fun k =>
    if k = k₀ then s k ∘ₗ linearMap (ψ k) else 0
  have hq : ∀ k, q k ∘ₗ linearMap (φ k) = 0 := fun k => by
    by_cases e : k = k₀
    · subst e
      simp [q, LinearMap.comp_assoc, hφψ]
    · simp [q, e]
  let f : ∀ k, Bool → (V k).obj →ₗ[ℂ] (V k).obj := fun k b =>
    linearMap (markedInclusion φ (k, b)) ∘ₗ markedRetraction ρ q (k, b)
  have hf : (fun k => ∑ b, f k b) = fun k => LinearMap.id := funext fun k => by
    rw [Fintype.sum_bool]
    show linearMap (φ k) ∘ₗ ρ k + LinearMap.id ∘ₗ q k = _
    by_cases e : k = k₀
    · subst e
      simpa [q] using hone
    · simp [q, e, (hother k e).1]
  have hid := lineMap_sum f c
  rw [hf, lineMap_id] at hid
  conv_lhs => rw [closedTrace, ← LinearMap.comp_id (closedMap V w c hw ∘ₗ cutWeight V c), hid]
  let term : (Fin (n + 1) → Bool) → ℂ := fun S => LinearMap.trace ℂ (EndsVec (upEnds (V ∘ c)))
    (closedMap V w c hw ∘ₗ cutWeight V c ∘ₗ
      lineMap (V := V ∘ Prod.fst) (V' := V ∘ Prod.fst) (fun x => f x.1 x.2) fun a => (c a, S a))
  have hdist : LinearMap.trace ℂ (EndsVec (upEnds (V ∘ c))) ((closedMap V w c hw ∘ₗ cutWeight V c)
      ∘ₗ ∑ S : Fin (n + 1) → Bool, lineMap (V := V ∘ Prod.fst) (V' := V ∘ Prod.fst)
        (fun x => f x.1 x.2) fun a => (c a, S a)) = ∑ S, term S :=
    (congrArg _ (map_sum (LinearMap.llcomp ℂ _ _ _ (closedMap V w c hw ∘ₗ cutWeight V c)) _
        _)).trans
      (map_sum _ _ _)
  refine hdist.trans ?_
  let S₀ : Fin (n + 1) → Bool := fun a => decide (c a ≠ k₀)
  have hne : (fun _ => true : Fin (n + 1) → Bool) ≠ S₀ := fun e => by
    obtain ⟨a, ha⟩ := hk₀
    simpa [S₀, ha] using congrFun e a
  rw [Fintype.sum_eq_add (fun _ => true) S₀ hne fun S ⟨h₁, h₂⟩ => ?_]
  · congr 1
    · refine Eq.trans ?_ (trace_comp_inclusion w c hw φ ρ hρ)
      refine congrArg (fun L => LinearMap.trace ℂ (EndsVec (upEnds (V ∘ c)))
        (closedMap V w c hw ∘ₗ cutWeight V c ∘ₗ L)) ?_
      exact (lineMap_relabel (V := V ∘ Prod.fst) (V' := V ∘ Prod.fst) (fun x => f x.1 x.2)
        (fun k => (k, true)) c).symm
    · refine Eq.trans ?_ (trace_comp_projection w c hw ψ s hs)
      refine congrArg (fun L => LinearMap.trace ℂ (EndsVec (upEnds (V ∘ c)))
        (closedMap V w c hw ∘ₗ cutWeight V c ∘ₗ L)) ?_
      refine (lineMap_relabel (V := V ∘ Prod.fst) (V' := V ∘ Prod.fst) (fun x => f x.1 x.2)
        (fun k => (k, decide (k ≠ k₀))) c).symm.trans (congrArg (lineMap · c) (funext fun k => ?_))
      by_cases e : k = k₀
      · subst e
        simp only [ne_eq, not_true, decide_false]
        show LinearMap.id ∘ₗ q k = _
        simp [q]
      · simp only [ne_eq, e, not_false_iff, decide_true]
        exact (hother k e).1.trans (hother k e).2.symm
  · by_cases hoff : ∀ a, c a ≠ k₀ → S a = true
    · refine trace_comp_marked_eq_zero w c hw φ ρ q hq S fun hfix => ?_
      obtain ⟨a₀, ha₀⟩ := hk₀
      have hconst : ∀ a, c a = k₀ → S a = S a₀ := fun a ha => hcycle S hoff hfix a a₀ ha ha₀
      cases e : S a₀
      · refine h₂ (funext fun a => ?_)
        by_cases ha : c a = k₀
        · simp [S₀, ha, hconst a ha, e]
        · simp [S₀, ha, hoff a ha]
      · refine h₁ (funext fun a => ?_)
        by_cases ha : c a = k₀
        · rw [hconst a ha, e]
        · exact hoff a ha
    · push Not at hoff
      obtain ⟨a, ha, hSa⟩ := hoff
      have hz : lineMap (V := V ∘ Prod.fst) (V' := V ∘ Prod.fst) (fun x => f x.1 x.2)
          (fun a => (c a, S a)) = 0 := by
        refine lineMap_eq_zero _ _ a ?_
        rw [Bool.eq_false_iff.2 hSa]
        show LinearMap.id ∘ₗ q (c a) = 0
        simp [q, ha]
      show LinearMap.trace ℂ (EndsVec (upEnds (V ∘ c)))
          (closedMap V w c hw ∘ₗ cutWeight V c ∘ₗ _) = 0
      rw [hz]
      simp

end Canon.UnrolledWeightModule
