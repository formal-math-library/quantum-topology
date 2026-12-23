import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Monoidal
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Satellite
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Basic
import Canon.Other.Proofs.QuantumInvariant.TensorPlaces
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Bialgebra.GroupLike

/-!
# Lines of modules inside a tensor power

Let the module of every label sit in one space `M` as a summand. The tensor product of the modules
along a line then sits in the tensor power of `M`, where a word of crossings acts by maps on
neighbouring places. So the trace of the word on the line, against a group-like element, is the
trace on the tensor power of those maps against the maps that the element induces on `M`.

## Main definitions

* `Canon.BraidLine.lineInclusion`, `Canon.BraidLine.lineProjection`

## Main results

* `Canon.BraidLine.lineInclusion_act`: the action of a word is that of the maps on places.
* `Canon.BraidLine.trace_prod_mul_map_eq`: the trace of a closed word.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon.BraidLine

open SlicedTangle (swapAt)

universe u v w

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Bialgebra k H]
  {P : ObjectProperty (FinDimModule k H)} [P.IsMonoidal] {α : Type w} (f : α → P.FullSubcategory)
  {M : Type u} [AddCommGroup M] [Module k M]
  (ι₀ : ∀ a, (f a).obj →ₗ[k] M) (π₀ : ∀ a, M →ₗ[k] (f a).obj)

/-- A morphism of modules of a full subcategory, as a linear map. -/
abbrev moduleMap {X Y : P.FullSubcategory} (φ : X ⟶ Y) : X.obj →ₗ[k] Y.obj :=
  φ.hom.hom.hom.hom

/-- One more factor in front of a tensor power. -/
def consPlace (n : ℕ) :
    M →ₗ[k] (⨂[k] _ : Fin n, M) →ₗ[k] ⨂[k] _ : Fin (n + 1), M :=
  (PiTensorProduct.lift (R := k) (s := fun _ : Fin n => M)).toLinearMap ∘ₗ
    (PiTensorProduct.tprod k (s := fun _ : Fin (n + 1) => M)).curryLeft

@[simp]
theorem consPlace_tprod (n : ℕ) (x : M) (v : Fin n → M) :
    consPlace n x (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k (Fin.cons x v) := by
  simp [consPlace]

/-- The line of the modules of a list inside the tensor power. -/
def lineInclusion : ∀ (L : List α) (n : ℕ), L.length = n →
    ((tensorList f L).obj →ₗ[k] ⨂[k] _ : Fin n, M)
  | [], 0, _ => LinearMap.toSpanSingleton k _ (PiTensorProduct.tprod k isEmptyElim)
  | a :: L, n + 1, h => TensorProduct.lift
      ((consPlace n).compl₁₂ (ι₀ a) (lineInclusion L n (Nat.succ.inj h)))
  | [], _ + 1, h => absurd h (by simp)
  | _ :: _, 0, h => absurd h (by simp)

/-- The tensor power projected to the line of the modules of a list. -/
def lineProjection : ∀ (L : List α) (n : ℕ), L.length = n →
    ((⨂[k] _ : Fin n, M) →ₗ[k] (tensorList f L).obj)
  | [], 0, _ => PiTensorProduct.lift (MultilinearMap.constOfIsEmpty k _ (1 : k))
  | a :: L, n + 1, h => PiTensorProduct.lift <| LinearMap.uncurryLeft
      { toFun := fun x => (TensorProduct.mk k (f a).obj (tensorList f L).obj (π₀ a x) ∘ₗ
          lineProjection L n (Nat.succ.inj h)).compMultilinearMap (PiTensorProduct.tprod k)
        map_add' := fun x y => MultilinearMap.ext fun v =>
          (congrArg (· ⊗ₜ[k] _) (map_add (π₀ a) x y)).trans (TensorProduct.add_tmul _ _ _)
        map_smul' := fun r x => MultilinearMap.ext fun v =>
          (congrArg (· ⊗ₜ[k] _) (map_smul (π₀ a) r x)).trans
            (TensorProduct.smul_tmul' r _ _).symm }
  | [], _ + 1, h => absurd h (by simp)
  | _ :: _, 0, h => absurd h (by simp)

theorem lineInclusion_tmul (a : α) (L : List α) (n : ℕ) (h : (a :: L).length = n + 1)
    (u : (f a).obj) (y : (tensorList f L).obj) :
    lineInclusion f ι₀ (a :: L) (n + 1) h (u ⊗ₜ[k] y) =
      consPlace n (ι₀ a u) (lineInclusion f ι₀ L n (Nat.succ.inj h) y) :=
  rfl

theorem lineProjection_tprod_cons (a : α) (L : List α) (n : ℕ) (h : (a :: L).length = n + 1)
    (x : M) (v : Fin n → M) :
    lineProjection f π₀ (a :: L) (n + 1) h (PiTensorProduct.tprod k (Fin.cons x v)) =
      π₀ a x ⊗ₜ[k] lineProjection f π₀ L n (Nat.succ.inj h) (PiTensorProduct.tprod k v) := by
  refine (PiTensorProduct.lift.tprod _).trans ?_
  simp only [LinearMap.uncurryLeft_apply, Fin.cons_zero, Fin.tail_cons]
  rfl

/-- Projecting the included line gives it back. -/
theorem lineProjection_lineInclusion : ∀ (L : List α) (n : ℕ) (h : L.length = n),
    (∀ a ∈ L, π₀ a ∘ₗ ι₀ a = LinearMap.id) →
      lineProjection f π₀ L n h ∘ₗ lineInclusion f ι₀ L n h = LinearMap.id
  | [], 0, h, _ => by
    refine LinearMap.ext_ring ?_
    show lineProjection f π₀ [] 0 h
      (LinearMap.toSpanSingleton k _ (PiTensorProduct.tprod k isEmptyElim) (1 : k)) = (1 : k)
    rw [LinearMap.toSpanSingleton_apply_one]
    exact PiTensorProduct.lift.tprod _
  | a :: L, n + 1, h, hι => by
    refine TensorProduct.ext' fun u y => ?_
    have ih := LinearMap.congr_fun (lineProjection_lineInclusion L n (Nat.succ.inj h)
      fun b hb => hι b (List.mem_cons_of_mem _ hb)) y
    refine (congrArg (lineProjection f π₀ _ _ h) (lineInclusion_tmul f ι₀ a L n h u y)).trans ?_
    have key : ∀ z, lineProjection f π₀ (a :: L) (n + 1) h (consPlace n (ι₀ a u) z) =
        π₀ a (ι₀ a u) ⊗ₜ[k] lineProjection f π₀ L n (Nat.succ.inj h) z := fun z => by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod r v =>
        rw [map_smul, map_smul, consPlace_tprod]
        refine (congrArg (r • ·) (lineProjection_tprod_cons f π₀ a L n h _ v)).trans ?_
        rw [map_smul]
        exact (TensorProduct.tmul_smul r _ _).symm
      | add z z' hz hz' =>
        rw [map_add, map_add, hz, hz', map_add]
        exact (TensorProduct.tmul_add _ _ _).symm
    rw [key]
    exact congrArg₂ (· ⊗ₜ[k] ·) (LinearMap.congr_fun (hι a List.mem_cons_self) u) ih
  | [], _ + 1, h, _ => absurd h (by simp)
  | _ :: _, 0, h, _ => absurd h (by simp)

omit [P.IsMonoidal] in
/-- The two places in front are filled from a pair. -/
theorem pairMap_consPlace_consPlace (T : Module.End k (M ⊗[k] M)) (n : ℕ)
    (h : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨0 + 1, by omega⟩) (x y : M) (z : ⨂[k] _ : Fin n, M) :
    pairMap T h (consPlace (n + 1) x (consPlace n y z)) =
      TensorProduct.lift ((consPlace (n + 1)).compl₂ ((consPlace n).flip z)) (T (x ⊗ₜ y)) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    have e : ∀ t : M ⊗[k] M, insertPair h (Fin.cons x (Fin.cons y v)) t =
        TensorProduct.lift ((consPlace (n + 1)).compl₂
          ((consPlace n).flip (PiTensorProduct.tprod k v))) t := fun t => by
      induction t with
      | zero => rw [map_zero, map_zero]
      | tmul a b =>
        simp only [insertPair_tmul, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
          LinearMap.flip_apply, consPlace_tprod]
        refine congrArg _ (funext fun p => ?_)
        refine Fin.cases ?_ (fun q => ?_) p
        · simp [Function.update]
        · refine Fin.cases ?_ (fun q => ?_) q
          · simp [Function.update]
          · simp [Function.update, Fin.ext_iff]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    have hxy : T (x ⊗ₜ[k] y) =
        T ((Fin.cons x (Fin.cons y v) : Fin (n + 2) → M) ⟨0, by omega⟩ ⊗ₜ[k]
          (Fin.cons x (Fin.cons y v) : Fin (n + 2) → M) ⟨0 + 1, by omega⟩) := rfl
    simp only [map_smul, consPlace_tprod, pairMap_tprod, e, ← hxy]
    generalize T (x ⊗ₜ[k] y) = t
    induction t with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | add z z' hz hz' =>
    simp only [map_add, hz, hz']
    generalize T (x ⊗ₜ[k] y) = t
    induction t with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ← ha, ← hb]; abel

omit [P.IsMonoidal] in
/-- A map on two later places passes the factor in front. -/
theorem pairMap_succ_consPlace (T : Module.End k (M ⊗[k] M)) {n : ℕ} {i j : Fin n} (h : i ≠ j)
    (h' : i.succ ≠ j.succ) (x : M) (z : ⨂[k] _ : Fin n, M) :
    pairMap T h' (consPlace n x z) = consPlace n x (pairMap T h z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    have e : ∀ t : M ⊗[k] M, insertPair h' (Fin.cons x v) t =
        consPlace n x (insertPair h v t) := fun t => by
      induction t with
      | zero => simp
      | tmul a b => simp [Fin.cons_update]
      | add a b ha hb => simp only [map_add, ha, hb]
    simp only [map_smul, consPlace_tprod, pairMap_tprod, e, Fin.cons_succ]
  | add z z' hz hz' => simp only [map_add, hz, hz']

theorem mem_swapAt : ∀ {L : List α} {i : ℕ} {a : α}, a ∈ swapAt L i → a ∈ L
  | [], _, _, h => by simp [swapAt] at h
  | [_], 0, _, h => by simpa [swapAt] using h
  | _ :: _ :: _, 0, _, h => by
    simp only [swapAt, List.mem_cons] at h ⊢
    tauto
  | b :: L, i + 1, a, h => by
    rcases List.mem_cons.1 (by cases L <;> simpa [swapAt] using h :
      a ∈ b :: swapAt L i) with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_swapAt h)

variable [BraidedCategory P.FullSubcategory]

/-- A crossing on a line acts on the tensor power by the map on its two places. -/
theorem pairMap_lineInclusion (o : Bool) (T : Module.End k (M ⊗[k] M)) :
    ∀ (L : List α), (∀ a ∈ L, ∀ b ∈ L,
      T ∘ₗ TensorProduct.map (ι₀ a) (ι₀ b) =
        TensorProduct.map (ι₀ b) (ι₀ a) ∘ₗ moduleMap (overUnder (f a) (f b) o)) →
    ∀ (i n : ℕ) (hi : i + 1 < n) (h : L.length = n) (h' : (swapAt L i).length = n)
      (hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩) (z : (tensorList f L).obj),
      pairMap T hne (lineInclusion f ι₀ L n h z) =
        lineInclusion f ι₀ (swapAt L i) n h' (moduleMap (cross f L i o) z)
  | a :: b :: L, hT, 0, n, _, h, h', hne, z => by
    obtain ⟨n, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by simp at h; omega⟩
    refine LinearMap.congr_fun (f := pairMap T hne ∘ₗ lineInclusion f ι₀ _ _ h)
      (g := lineInclusion f ι₀ _ _ h' ∘ₗ moduleMap (cross f (a :: b :: L) 0 o))
      (TensorProduct.ext' fun u vy => ?_) z
    refine LinearMap.congr_fun (f := (pairMap T hne ∘ₗ lineInclusion f ι₀ _ _ h) ∘ₗ
        TensorProduct.mk k (f a).obj (tensorList f (b :: L)).obj u)
      (g := (lineInclusion f ι₀ _ _ h' ∘ₗ moduleMap (cross f (a :: b :: L) 0 o)) ∘ₗ
        TensorProduct.mk k (f a).obj (tensorList f (b :: L)).obj u)
      (TensorProduct.ext' fun v y => ?_) vy
    have hL : L.length = n := Nat.succ.inj (Nat.succ.inj h)
    refine (pairMap_consPlace_consPlace T n hne _ _ (lineInclusion f ι₀ L n hL y)).trans ?_
    refine (congrArg _ (LinearMap.congr_fun
      (hT a List.mem_cons_self b (by simp)) (u ⊗ₜ[k] v))).trans ?_
    show TensorProduct.lift _ (TensorProduct.map (ι₀ b) (ι₀ a)
        (moduleMap (overUnder (f a) (f b) o) (u ⊗ₜ[k] v))) =
      lineInclusion f ι₀ (b :: a :: L) _ h'
        (TensorProduct.assoc k (f b).obj (f a).obj (tensorList f L).obj
          (moduleMap (overUnder (f a) (f b) o) (u ⊗ₜ[k] v) ⊗ₜ[k] y))
    generalize moduleMap (overUnder (f a) (f b) o) (u ⊗ₜ[k] v) = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]; exact (map_zero _).symm
    | add p q hp hq =>
      simp only [map_add, hp, hq, TensorProduct.add_tmul]
      exact (map_add _ _ _).symm
    | tmul p q => rfl
  | a :: L, hT, i + 1, n, hi, h, h', hne, z => by
    obtain ⟨n, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    have hswap : swapAt (a :: L) (i + 1) = a :: swapAt L i := by cases L <;> simp [swapAt]
    refine LinearMap.congr_fun (f := pairMap T hne ∘ₗ lineInclusion f ι₀ _ _ h)
      (g := lineInclusion f ι₀ _ _ h' ∘ₗ moduleMap (cross f (a :: L) (i + 1) o))
      (TensorProduct.ext' fun u y => ?_) z
    have hne₀ : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hl : (swapAt L i).length = n := by
      rw [SlicedTangle.length_swapAt]
      exact Nat.succ.inj h
    refine (pairMap_succ_consPlace T hne₀ hne _ _).trans ?_
    refine (congrArg _ (pairMap_lineInclusion o T L
      (fun c hc d hd => hT c (List.mem_cons_of_mem _ hc) d (List.mem_cons_of_mem _ hd))
      i n (by omega) (Nat.succ.inj h) hl hne₀ y)).trans ?_
    cases L <;> rfl
  | [], _, _, n, hi, h, _, _, _ => absurd h (by simp; omega)
  | [_], _, 0, n, hi, h, _, _, _ => absurd h (by simp; omega)

/-- The map of a letter on the tensor power. -/
def letterEnd (T : Bool → Module.End k (M ⊗[k] M)) {n : ℕ} (a : Fin (n - 1) × Bool) :
    Module.End k (⨂[k] _ : Fin n, M) :=
  pairMap (T a.2) (show (⟨a.1, by omega⟩ : Fin n) ≠ ⟨a.1 + 1, by omega⟩ by simp [Fin.ext_iff])

/-- A word on a line acts on the tensor power by the maps of its letters, the first lowest. -/
theorem lineInclusion_act (T : Bool → Module.End k (M ⊗[k] M)) {n : ℕ} :
    ∀ (v : BraidWord n) (L : List α), (∀ o, ∀ a ∈ L, ∀ b ∈ L,
      T o ∘ₗ TensorProduct.map (ι₀ a) (ι₀ b) =
        TensorProduct.map (ι₀ b) (ι₀ a) ∘ₗ moduleMap (overUnder (f a) (f b) o)) →
    ∀ (h : L.length = n) (h' : (top L (CableFormula.natLetters v)).length = n)
        (z : (tensorList f L).obj),
      lineInclusion f ι₀ _ n h' (moduleMap (act f L (CableFormula.natLetters v)) z) =
        (v.reverse.map (letterEnd T)).prod (lineInclusion f ι₀ L n h z)
  | [], L, _, _, _, _ => rfl
  | a :: v, L, hT, h, h', z => by
    have hl : (swapAt L a.1).length = n := by rw [SlicedTangle.length_swapAt]; exact h
    rw [List.reverse_cons, List.map_append, List.prod_append, Module.End.mul_apply,
      List.map_singleton, List.prod_singleton]
    refine Eq.trans ?_ (congrArg _ (pairMap_lineInclusion f ι₀ a.2 (T a.2) L (hT a.2) a.1 n
      (by omega) h hl (by simp [Fin.ext_iff]) z)).symm
    exact lineInclusion_act T v (swapAt L a.1)
      (fun o c hc d hd => hT o c (mem_swapAt hc) d (mem_swapAt hd)) hl h' _

omit [BraidedCategory P.FullSubcategory] in
/-- A group-like element induces on the tensor power the maps it induces on the factors. -/
theorem map_eq_lineInclusion_comp_action {g : H} (hg : IsGroupLikeElem k g) :
    ∀ (L : List α) (n : ℕ) (h : L.length = n) (K : Fin n → Module.End k M),
      (∀ (p : Fin n) a, L[(p : ℕ)]? = some a → K p = ι₀ a ∘ₗ (f a).obj.action g ∘ₗ π₀ a) →
      PiTensorProduct.map K = lineInclusion f ι₀ L n h ∘ₗ (tensorList f L).obj.action g ∘ₗ
        lineProjection f π₀ L n h
  | [], 0, h, K, _ => by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.comp_apply]
    refine Eq.trans ?_ (congrArg (fun y => lineInclusion f ι₀ [] 0 h
      ((tensorList f []).obj.action g y)) (PiTensorProduct.lift.tprod _).symm)
    show _ = LinearMap.toSpanSingleton k (⨂[k] _ : Fin 0, M)
      (PiTensorProduct.tprod k isEmptyElim) (Coalgebra.counit (R := k) g • (1 : k))
    rw [hg.counit_eq_one, one_smul, LinearMap.toSpanSingleton_apply_one]
    congr 1
    exact funext fun p => p.elim0
  | a :: L, n + 1, h, K, hK => by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    obtain ⟨x, v, rfl⟩ : ∃ x w, v = Fin.cons x w :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.comp_apply]
    refine Eq.trans ?_ (congrArg (fun y => lineInclusion f ι₀ (a :: L) (n + 1) h
      ((tensorList f (a :: L)).obj.action g y))
        (lineProjection_tprod_cons f π₀ a L n h x v).symm)
    have e : ∀ (u : (f a).obj) (y : (tensorList f L).obj),
        (tensorList f (a :: L)).obj.action g (u ⊗ₜ[k] y) =
          (f a).obj.action g u ⊗ₜ[k] (tensorList f L).obj.action g y := fun u y => by
      show FinDimModule.tensorAction (f a).obj (tensorList f L).obj g (u ⊗ₜ y) = _
      simp [FinDimModule.tensorAction, Module.endTensorEndAlgHom_apply, hg.comul_eq_tmul_self]
    refine Eq.trans ?_ (congrArg _ (e _ _)).symm
    have ih := LinearMap.congr_fun (map_eq_lineInclusion_comp_action hg L n (Nat.succ.inj h)
      (fun p => K p.succ) fun p b hb => hK p.succ b (by simpa using hb))
        (PiTensorProduct.tprod k v)
    rw [PiTensorProduct.map_tprod] at ih
    refine Eq.trans ?_ (lineInclusion_tmul f ι₀ a L n h _ _).symm
    refine Eq.trans ?_ (congrArg (consPlace n _) ih)
    rw [consPlace_tprod]
    refine congrArg _ (funext fun p => ?_)
    refine Fin.cases ?_ (fun q => ?_) p
    · simp [hK 0 a rfl]
    · simp
  | [], _ + 1, h, _, _ => absurd h (by simp)
  | _ :: _, 0, h, _, _ => absurd h (by simp)

/-- The trace on the tensor power of the maps of a word against those of a group-like element is
the trace of the word on the line against the element. -/
theorem trace_prod_mul_map_eq [FiniteDimensional k M] {g : H} (hg : IsGroupLikeElem k g)
    (T : Bool → Module.End k (M ⊗[k] M)) {n : ℕ} (L : List α)
    (hπ : ∀ a ∈ L, π₀ a ∘ₗ ι₀ a = LinearMap.id)
    (hT : ∀ o, ∀ a ∈ L, ∀ b ∈ L,
      T o ∘ₗ TensorProduct.map (ι₀ a) (ι₀ b) =
        TensorProduct.map (ι₀ b) (ι₀ a) ∘ₗ moduleMap (overUnder (f a) (f b) o))
    (h : L.length = n) (K : Fin n → Module.End k M)
    (hK : ∀ (p : Fin n) a, L[(p : ℕ)]? = some a → K p = ι₀ a ∘ₗ (f a).obj.action g ∘ₗ π₀ a)
    (v : BraidWord n) (hv : top L (CableFormula.natLetters v) = L) :
    LinearMap.trace k (⨂[k] _ : Fin n, M)
        ((v.reverse.map (letterEnd T)).prod * PiTensorProduct.map K) =
      LinearMap.trace k (tensorList f L).obj ((tensorList f L).obj.action g ∘ₗ
        moduleMap (act f L (CableFormula.natLetters v) ≫
            eqToHom (congrArg (tensorList f) hv))) := by
  have key : ∀ z, (v.reverse.map (letterEnd T)).prod (lineInclusion f ι₀ L n h z) =
      lineInclusion f ι₀ L n h
        (moduleMap (act f L (CableFormula.natLetters v) ≫ eqToHom (congrArg (tensorList f) hv))
            z) := by
    intro z
    have hgen : ∀ (L' : List α) (e : top L (CableFormula.natLetters v) = L') (h' : L'.length = n),
        (v.reverse.map (letterEnd T)).prod (lineInclusion f ι₀ L n h z) =
          lineInclusion f ι₀ L' n h'
            (moduleMap (act f L (CableFormula.natLetters v) ≫ eqToHom (congrArg (tensorList f) e))
                z) := by
      rintro _ rfl h'
      rw [eqToHom_refl, Category.comp_id]
      exact (lineInclusion_act f ι₀ T v L hT h h' z).symm
    exact hgen L hv h
  have : Module.Finite k (⨂[k] _ : Fin n, M) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun _ => Module.finBasis k M)
  set A := (v.reverse.map (letterEnd T)).prod
  set φ := moduleMap (act f L (CableFormula.natLetters v) ≫ eqToHom (congrArg (tensorList f) hv))
  set ι := lineInclusion f ι₀ L n h
  set π := lineProjection f π₀ L n h
  have hAι : A ∘ₗ ι = ι ∘ₗ φ := LinearMap.ext key
  rw [map_eq_lineInclusion_comp_action f ι₀ π₀ hg L n h K hK, Module.End.mul_eq_comp,
    ← LinearMap.comp_assoc, hAι, LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    LinearMap.comp_assoc, LinearMap.comp_assoc, lineProjection_lineInclusion f ι₀ π₀ L n h hπ,
    LinearMap.comp_id, LinearMap.trace_comp_comm']

end Canon.BraidLine

end
