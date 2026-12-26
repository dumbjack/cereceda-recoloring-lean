module

public import Mathlib

@[expose] public section

namespace SimpleGraph

open scoped Classical in
/-- The neighbours of `v` lying inside `s`. -/
noncomputable def neighborsWithin {V : Type*} (H : SimpleGraph V) (s : Finset V) (v : V) :
    Finset V := s.filter (H.Adj v)

/-- `H` is `r`-degenerate when every induced subgraph has a vertex of degree at most `r`, that is,
every nonempty vertex set contains a vertex with at most `r` neighbours inside it. -/
def IsDegenerate {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (neighborsWithin H s v).card ≤ r

end SimpleGraph

open SimpleGraph

namespace CerecedaConjecture

variable {V : Type*}

/-- `α` is a proper colouring of `G`. -/
def IsProper (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) : Prop :=
  ∀ u v, G.Adj u v → α u ≠ α v

/-- The proper colourings `α` and `β` of `G` are joined by at most `m` recolouring steps: there
is a sequence of `m + 1` proper colourings from `α` to `β` in which consecutive colourings differ
at no more than one vertex. -/
def ReachableIn (G : SimpleGraph V) {ℓ : ℕ} (α β : V → Fin ℓ) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V → Fin ℓ, f 0 = α ∧ f (Fin.last m) = β ∧ (∀ i, IsProper G (f i)) ∧
    ∀ i : Fin m, ∀ u v, f i.castSucc u ≠ f i.succ u → f i.castSucc v ≠ f i.succ v → u = v

section Proof

open scoped Classical

private lemma reachableIn_mono {G : SimpleGraph V} {ℓ m₁ m₂ : ℕ} {α β : V → Fin ℓ}
    (h : ReachableIn G α β m₁) (hm : m₁ ≤ m₂) : ReachableIn G α β m₂ := by
  rcases h with ⟨f, h0, hlast, hprop, hstep⟩
  refine ⟨fun i => if hi : i.1 ≤ m₁ then f ⟨i.1, Nat.lt_succ_of_le hi⟩ else β, ?_, ?_, ?_, ?_⟩
  · simp [h0]
  · by_cases hlt : m₂ ≤ m₁
    · have heq : m₂ = m₁ := le_antisymm hlt hm
      subst heq
      simpa [Fin.last] using hlast
    · simp [hlt]
  · intro i
    by_cases hi : i.1 ≤ m₁
    · simp only [hi, ↓reduceDIte]; exact hprop _
    · simp only [hi, ↓reduceDIte]; rw [← hlast]; exact hprop _
  · intro i u v hu hv
    by_cases hi : i.1 < m₁
    · have hi1 : i.1 ≤ m₁ := le_of_lt hi
      have hi2 : i.1 + 1 ≤ m₁ := hi
      simp only [Fin.val_castSucc, Fin.val_succ, hi1, hi2, ↓reduceDIte] at hu hv
      exact hstep ⟨i.1, hi⟩ u v hu hv
    · have hi2 : ¬ (i.1 + 1 ≤ m₁) := by omega
      by_cases hi1 : i.1 ≤ m₁
      · have heq : i.1 = m₁ := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hi1, hi2, ↓reduceDIte] at hu
        have : f ⟨i.1, Nat.lt_succ_of_le hi1⟩ = β := by
          convert hlast using 2
          ext; exact heq
        rw [this] at hu
        exact (hu rfl).elim
      · simp only [Fin.val_castSucc, Fin.val_succ, hi1, hi2, ↓reduceDIte] at hu
        exact (hu rfl).elim

private lemma reachableIn_comap {V W : Type*} {G : SimpleGraph V} {ℓ m : ℕ}
    (e : W ≃ V) {α β : V → Fin ℓ}
    (h : ReachableIn (G.comap e) (α ∘ e) (β ∘ e) m) :
    ReachableIn G α β m := by
  rcases h with ⟨f, h0, hlast, hprop, hstep⟩
  refine ⟨fun i v => f i (e.symm v), ?_, ?_, ?_, ?_⟩
  · ext v; simp [h0]
  · ext v; simp [hlast]
  · intro i u v huv
    exact hprop i (e.symm u) (e.symm v) (by simpa [SimpleGraph.comap_adj] using huv)
  · intro i u v hu hv
    have heq := hstep i (e.symm u) (e.symm v) hu hv
    exact e.symm.injective heq

private lemma isProper_comap {V W : Type*} {G : SimpleGraph V} {ℓ : ℕ}
    (e : W ≃ V) {α : V → Fin ℓ} (hα : IsProper G α) :
    IsProper (G.comap e) (α ∘ e) := by
  intro u v huv
  exact hα (e u) (e v) huv

/-! ### Out-neighbourhoods, feasibility, and degeneracy ordering -/

private noncomputable def outN {n : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (x : Fin n) : Finset (Fin n) :=
  H.filter (fun y => x < y ∧ G.Adj x y)

private noncomputable def outDeg {n : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (x : Fin n) : ℕ :=
  (outN G H x).card

private def IsAFeasible {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (L : Fin n → Finset (Fin ℓ)) (a : ℕ) : Prop :=
  ∀ x ∈ H, outDeg G H x + a + 1 ≤ (L x).card

private def IsProperOn {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (L : Fin n → Finset (Fin ℓ)) (α : Fin n → Fin ℓ) : Prop :=
  (∀ x ∈ H, α x ∈ L x) ∧ (∀ x ∈ H, ∀ y ∈ H, G.Adj x y → α x ≠ α y)

private lemma exists_degeneracy_ordering :
    ∀ {n d : ℕ} (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, outDeg (G.comap e) Finset.univ i ≤ d := by
  intro n
  induction n with
  | zero =>
    intro d G _
    exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | succ n ih =>
    intro d G hG
    obtain ⟨v0, _, hv0⟩ := hG Finset.univ Finset.univ_nonempty
    let e0 : Fin n ≃ {x : Fin (n + 1) // x ≠ v0} :=
      (Fintype.equivFinOfCardEq (by
        simp [Fintype.card_subtype_compl, Fintype.card_fin])).symm
    let G' : SimpleGraph (Fin n) := G.comap (fun i => (e0 i).1)
    have hG' : G'.IsDegenerate d := by
      intro s hs
      let s' : Finset (Fin (n + 1)) := s.image (fun i => (e0 i).1)
      have hs' : s'.Nonempty := hs.image _
      obtain ⟨w, hw, hdeg⟩ := hG s' hs'
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      refine ⟨u, hu, ?_⟩
      have hcard : (neighborsWithin G' s u).card ≤ (neighborsWithin G s' (e0 u).1).card := by
        refine Finset.card_le_card_of_injOn (fun i => (e0 i).1) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, neighborsWithin, Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_image_of_mem _ hx.1, hx.2⟩
        · intro x _ y _ hxy
          exact e0.injective (Subtype.ext hxy)
      exact hcard.trans hdeg
    obtain ⟨e1, he1⟩ := ih G' hG'
    let emb : Fin (n + 1) → Fin (n + 1) :=
      Fin.cases v0 (fun i => (e0 (e1 i)).1)
    have hinj : Function.Injective emb := by
      intro a b
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases (fun _ => rfl) (fun j h => ?_) b
        simp only [emb, Fin.cases_zero, Fin.cases_succ] at h
        exact ((e0 (e1 j)).2 h.symm).elim
      · intro i
        refine Fin.cases (fun h => ?_) (fun j h => ?_) b
        · simp only [emb, Fin.cases_zero, Fin.cases_succ] at h
          exact ((e0 (e1 i)).2 h).elim
        · simp only [emb, Fin.cases_succ] at h
          exact congrArg Fin.succ (e1.injective (e0.injective (Subtype.ext h)))
    let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.ofBijective emb (Finite.injective_iff_bijective.mp hinj)
    refine ⟨e, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · have hle : (outN (G.comap e) Finset.univ 0).card ≤
          (neighborsWithin G Finset.univ v0).card := by
        refine Finset.card_le_card_of_injOn (fun j => e j) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, outN, neighborsWithin, Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hj.2.2⟩
        · intro x _ y _ hxy; exact e.injective hxy
      exact hle.trans hv0
    · intro k
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
      let predJ : Fin (n + 1) → Fin n := fun j => ⟨j.1 - 1, by omega⟩
      have hle : (outN (G.comap e) Finset.univ k.succ).card ≤
          (outN (G'.comap e1) Finset.univ k).card := by
        refine Finset.card_le_card_of_injOn predJ ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, outN, Finset.mem_filter] at hj ⊢
          have hkj : k.1 + 1 < j.1 := hj.2.1
          refine ⟨Finset.mem_univ _, by simp [predJ, Fin.lt_def]; omega, ?_⟩
          have hpred_succ : (predJ j).succ = j := by
            ext; simp [predJ]; omega
          have hej : e j = (e0 (e1 (predJ j))).1 := by
            rw [← hpred_succ]; rfl
          have hek : e k.succ = (e0 (e1 k)).1 := rfl
          have hadj : G.Adj (e k.succ) (e j) := hj.2.2
          rw [hek, hej] at hadj
          exact hadj
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, outN, Finset.mem_filter] at hx hy
          have hkx : k.1 + 1 < x.1 := hx.2.1
          have hky : k.1 + 1 < y.1 := hy.2.1
          have hval : x.1 - 1 = y.1 - 1 := congrArg Fin.val hxy
          ext; omega
      exact hle.trans (he1 k)

/-! ### List-recolouring sequences (`LRecol`) -/

private inductive LRecol {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (L : Fin n → Finset (Fin ℓ)) :
    (Fin n → Fin ℓ) → (Fin n → Fin ℓ) → List (Fin n × Fin ℓ) → Prop where
  | nil {α} : IsProperOn G H L α → LRecol G H L α α []
  | cons {α γ v c steps} :
      IsProperOn G H L α →
      v ∈ H →
      LRecol G H L (Function.update α v c) γ steps →
      LRecol G H L α γ ((v, c) :: steps)

private lemma LRecol.start_proper {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α β : Fin n → Fin ℓ} {steps : List (Fin n × Fin ℓ)}
    (h : LRecol G H L α β steps) : IsProperOn G H L α := by
  cases h with
  | nil hα => exact hα
  | cons hα _ _ => exact hα

private lemma LRecol.end_proper {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α β : Fin n → Fin ℓ} {steps : List (Fin n × Fin ℓ)}
    (h : LRecol G H L α β steps) : IsProperOn G H L β := by
  induction h with
  | nil hα => exact hα
  | cons _ _ _ ih => exact ih

private lemma LRecol.eq_outside {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α β : Fin n → Fin ℓ} {steps : List (Fin n × Fin ℓ)}
    (h : LRecol G H L α β steps) : ∀ u, u ∉ H → β u = α u := by
  induction h with
  | nil _ => intro _ _; rfl
  | cons _ hv _ ih =>
    intro u hu
    rw [ih u hu]
    exact Function.update_of_ne (by rintro rfl; exact hu hv) _ _

private lemma LRecol.mem_H_of_mem {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α β : Fin n → Fin ℓ} {steps : List (Fin n × Fin ℓ)}
    (h : LRecol G H L α β steps) : ∀ p ∈ steps, p.1 ∈ H := by
  induction h with
  | nil _ => intro p hp; cases hp
  | cons _ hv _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hv
    · exact ih p hp

private lemma LRecol.trans {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α β γ : Fin n → Fin ℓ} {s₁ s₂ : List (Fin n × Fin ℓ)}
    (h₁ : LRecol G H L α β s₁) (h₂ : LRecol G H L β γ s₂) :
    LRecol G H L α γ (s₁ ++ s₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hα hv _ ih => exact LRecol.cons hα hv (ih h₂)

private lemma LRecol.single {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α : Fin n → Fin ℓ} {v : Fin n} {c : Fin ℓ}
    (hα : IsProperOn G H L α) (hv : v ∈ H) (hc : c ∈ L v)
    (hfree : ∀ u ∈ H, G.Adj v u → α u ≠ c) :
    LRecol G H L α (Function.update α v c) [(v, c)] := by
  refine LRecol.cons hα hv (LRecol.nil ⟨?_, ?_⟩)
  · intro x hx
    by_cases hxv : x = v
    · subst hxv; simpa using hc
    · rw [Function.update_of_ne hxv]; exact hα.1 x hx
  · intro x hx y hy hxy
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := fun h => G.loopless.irrefl x (h ▸ hxy)
      rw [Function.update_self, Function.update_of_ne hyv]
      exact (hfree y hy hxy).symm
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self, Function.update_of_ne hxv]
        exact hfree x hx hxy.symm
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hα.2 x hx y hy hxy

private lemma LRecol.symm {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α β : Fin n → Fin ℓ} {s : List (Fin n × Fin ℓ)}
    (h : LRecol G H L α β s) :
    ∃ s', LRecol G H L β α s' ∧ s'.length = s.length := by
  induction h with
  | nil hα => exact ⟨[], LRecol.nil hα, rfl⟩
  | @cons α γ v c steps hα hv hrest ih =>
    rcases ih with ⟨s', hs', hlen⟩
    have hback : LRecol G H L (Function.update α v c) α [(v, α v)] := by
      have hupd : Function.update (Function.update α v c) v (α v) = α := by
        ext u
        by_cases huv : u = v
        · subst huv; simp
        · simp [Function.update_of_ne huv]
      refine LRecol.cons hrest.start_proper hv ?_
      rw [hupd]
      exact LRecol.nil hα
    exact ⟨s' ++ [(v, α v)], hs'.trans hback, by simp [hlen]⟩

/-- Remark 1 of Bousquet–Heinrich: lifting a list-recolouring on an induced subset `H₁ ⊆ H`. -/
private lemma LRecol.lift {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H H₁ : Finset (Fin n)}
    {L L₁ : Fin n → Finset (Fin ℓ)} {α β : Fin n → Fin ℓ} {s : List (Fin n × Fin ℓ)}
    (hsub : H₁ ⊆ H)
    (hα : IsProperOn G H L α)
    (hL : ∀ x ∈ H₁, ∀ c ∈ L₁ x, c ∈ L x ∧ ∀ y ∈ H \ H₁, G.Adj x y → α y ≠ c)
    (hrec : LRecol G H₁ L₁ α β s) :
    LRecol G H L α β s := by
  induction hrec with
  | nil _ => exact LRecol.nil hα
  | @cons α γ v c steps _ hv hrest ih =>
    have hnext₁ : IsProperOn G H₁ L₁ (Function.update α v c) := hrest.start_proper
    have hc₁ : c ∈ L₁ v := by simpa using hnext₁.1 v hv
    obtain ⟨hcL, hcOut⟩ := hL v hv c hc₁
    have hnext : IsProperOn G H L (Function.update α v c) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        by_cases hxv : x = v
        · subst hxv; simpa using hcL
        · rw [Function.update_of_ne hxv]; exact hα.1 x hx
      · intro x hx y hy hxy
        by_cases hxv : x = v
        · subst hxv
          have hyv : y ≠ x := fun h => G.loopless.irrefl x (h ▸ hxy)
          rw [Function.update_self, Function.update_of_ne hyv]
          by_cases hy₁ : y ∈ H₁
          · have := hnext₁.2 x hv y hy₁ hxy
            simpa [Function.update_of_ne hyv] using this
          · exact (hcOut y (Finset.mem_sdiff.mpr ⟨hy, hy₁⟩) hxy).symm
        · by_cases hyv : y = v
          · subst hyv
            rw [Function.update_self, Function.update_of_ne hxv]
            by_cases hx₁ : x ∈ H₁
            · have := hnext₁.2 x hx₁ y hv hxy
              simpa [Function.update_of_ne hxv] using this
            · exact hcOut x (Finset.mem_sdiff.mpr ⟨hx, hx₁⟩) hxy.symm
          · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
            exact hα.2 x hx y hy hxy
    refine LRecol.cons hα (hsub hv) (ih hnext ?_)
    intro x hx c' hc'
    obtain ⟨hc'L, hc'Out⟩ := hL x hx c' hc'
    refine ⟨hc'L, fun y hy hxy => ?_⟩
    have hyv : y ≠ v := fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hv)
    rw [Function.update_of_ne hyv]
    exact hc'Out y hy hxy

private lemma LRecol.toReachableIn {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α β : Fin n → Fin ℓ} {s : List (Fin n × Fin ℓ)}
    (h : LRecol G Finset.univ L α β s) :
    ReachableIn G α β s.length := by
  induction h with
  | @nil α hα =>
    refine ⟨fun _ => α, rfl, rfl, fun _ u v huv => hα.2 u (Finset.mem_univ _) v (Finset.mem_univ _) huv,
      fun i => i.elim0⟩
  | @cons α γ v c steps hα _ _ ih =>
    rcases ih with ⟨f, h0, hlast, hprop, hstep⟩
    refine ⟨Fin.cons α f, rfl, by simpa using hlast, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => hprop j) i
      intro u w huw
      exact hα.2 u (Finset.mem_univ _) w (Finset.mem_univ _) huw
    · intro i u w
      refine Fin.cases ?_ ?_ i
      · intro hu hw
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one, h0] at hu hw
        have huv : u = v := by
          by_contra hne
          exact hu (Function.update_of_ne hne c α).symm
        have hwv : w = v := by
          by_contra hne
          exact hw (Function.update_of_ne hne c α).symm
        exact huv.trans hwv.symm
      · intro j hu hw
        have h1 : (Fin.cons α f : Fin (steps.length + 2) → Fin n → Fin ℓ) j.succ.castSucc = f j.castSucc := by
          rw [Fin.castSucc_succ]; exact Fin.cons_succ (α := fun _ => Fin n → Fin ℓ) α f j.castSucc
        have h2 : (Fin.cons α f : Fin (steps.length + 2) → Fin n → Fin ℓ) j.succ.succ = f j.succ :=
          Fin.cons_succ (α := fun _ => Fin n → Fin ℓ) α f j.succ
        rw [h1, h2] at hu hw
        exact hstep j u w hu hw

/-! ### Lemma 7 (Base case: `U.card ≤ 2 * a`) -/

private def vCount {n ℓ : ℕ} (s : List (Fin n × Fin ℓ)) (v : Fin n) : ℕ :=
  (s.filter (fun p => p.1 == v)).length

private lemma vCount_nil {n ℓ : ℕ} (v : Fin n) : vCount ([] : List (Fin n × Fin ℓ)) v = 0 := rfl

private lemma vCount_cons {n ℓ : ℕ} (p : Fin n × Fin ℓ) (s : List (Fin n × Fin ℓ)) (v : Fin n) :
    vCount (p :: s) v = (if p.1 = v then 1 else 0) + vCount s v := by
  unfold vCount
  by_cases h : p.1 = v
  · simp [h, Nat.add_comm]
  · simp [h]

private lemma vCount_append {n ℓ : ℕ} (s₁ s₂ : List (Fin n × Fin ℓ)) (v : Fin n) :
    vCount (s₁ ++ s₂) v = vCount s₁ v + vCount s₂ v := by
  unfold vCount
  rw [List.filter_append, List.length_append]

private lemma length_eq_sum_vCount {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α β : Fin n → Fin ℓ} {s : List (Fin n × Fin ℓ)}
    (h : LRecol G H L α β s) :
    s.length = ∑ x ∈ H, vCount s x := by
  induction h with
  | nil _ => simp [vCount]
  | @cons α γ v c steps _ hv _ ih =>
    simp only [List.length_cons, ih]
    have : ∑ x ∈ H, vCount ((v, c) :: steps) x =
        (∑ x ∈ H, if v = x then 1 else 0) + ∑ x ∈ H, vCount steps x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [vCount_cons]
    rw [this]
    have hsum1 : (∑ x ∈ H, if v = x then 1 else 0) = 1 := by
      simp [Finset.sum_ite_eq, hv]
    omega

private lemma filter_adj_eq_sum_vCount {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α β : Fin n → Fin ℓ} {s : List (Fin n × Fin ℓ)}
    (h : LRecol G H L α β s) (v₀ : Fin n) :
    (s.filter (fun p => decide (G.Adj v₀ p.1))).length =
      ∑ x ∈ H.filter (G.Adj v₀), vCount s x := by
  induction h with
  | nil _ => simp [vCount]
  | @cons α γ v c steps _ hv _ ih =>
    have hsum : ∑ x ∈ H.filter (G.Adj v₀), vCount ((v, c) :: steps) x =
        (∑ x ∈ H.filter (G.Adj v₀), if v = x then 1 else 0) +
          ∑ x ∈ H.filter (G.Adj v₀), vCount steps x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => vCount_cons _ _ _
    rw [hsum, ← ih]
    rw [Finset.sum_ite_eq (H.filter (G.Adj v₀)) v (fun _ => 1)]
    by_cases hadj : G.Adj v₀ v
    · simp [hadj, hv, Nat.add_comm]
    · simp [hadj]

/-- Split a list into a prefix with at most `k` elements satisfying `P` and the remaining tail:
either the tail is empty, or the prefix has exactly `k` elements satisfying `P`. -/
private lemma list_split_at_k_filter {α : Type*} (P : α → Bool) :
    ∀ (k : ℕ) (l : List α),
      ∃ pref tail, l = pref ++ tail ∧
        (pref.filter P).length ≤ k ∧
        (tail = [] ∨ (pref.filter P).length = k) ∧
        ∀ x ∈ pref.filter P, x ∈ (l.filter P).take k := by
  intro k l
  induction l generalizing k with
  | nil =>
    exact ⟨[], [], rfl, Nat.zero_le _, Or.inl rfl, by simp⟩
  | cons a t ih =>
    cases hk : k with
    | zero =>
      exact ⟨[], a :: t, rfl, le_rfl, Or.inr rfl, by simp⟩
    | succ k' =>
      cases hPa : P a with
      | false =>
        obtain ⟨pref, tail, heq, hle, hor, hmem⟩ := ih (k' + 1)
        refine ⟨a :: pref, tail, by simp [heq], by simpa [hPa] using hle, ?_, ?_⟩
        · simpa [hPa] using hor
        · intro x hx
          simp only [List.filter_cons, hPa] at hx ⊢
          exact hmem x hx
      | true =>
        obtain ⟨pref, tail, heq, hle, hor, hmem⟩ := ih k'
        refine ⟨a :: pref, tail, by simp [heq], ?_, ?_, ?_⟩
        · simp [hPa]; omega
        · rcases hor with rfl | hlen
          · exact Or.inl rfl
          · right; simp [hPa, hlen]
        · intro x hx
          simp only [List.filter_cons, hPa, ↓reduceIte, List.take_succ_cons, List.mem_cons] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (hmem x hx)

private lemma LRecol.split_append {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α γ : Fin n → Fin ℓ} {s₁ s₂ : List (Fin n × Fin ℓ)}
    (h : LRecol G H L α γ (s₁ ++ s₂)) :
    ∃ β, LRecol G H L α β s₁ ∧ LRecol G H L β γ s₂ := by
  induction s₁ generalizing α with
  | nil =>
    exact ⟨α, LRecol.nil h.start_proper, h⟩
  | cons p t ih =>
    cases h with
    | cons hα hv hrest =>
      obtain ⟨β, h₁, h₂⟩ := ih hrest
      exact ⟨β, LRecol.cons hα hv h₁, h₂⟩

private lemma LRecol.run_safe {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {v₀ : Fin n} {α β : Fin n → Fin ℓ}
    {s : List (Fin n × Fin ℓ)}
    (hv₀ : v₀ ∈ H)
    (hα : IsProperOn G H L α)
    (hrec : LRecol G (H.erase v₀) L α β s)
    (hsafe : ∀ p ∈ s, G.Adj v₀ p.1 → p.2 ≠ α v₀) :
    LRecol G H L α β s := by
  induction hrec with
  | nil _ => exact LRecol.nil hα
  | @cons α γ u c steps _ hu hrest ih =>
    have huv₀ : u ≠ v₀ := (Finset.mem_erase.mp hu).1
    have huH : u ∈ H := (Finset.mem_erase.mp hu).2
    have hnext' : IsProperOn G (H.erase v₀) L (Function.update α u c) := hrest.start_proper
    have hnext : IsProperOn G H L (Function.update α u c) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        by_cases hxu : x = u
        · subst hxu; exact hnext'.1 x hu
        · rw [Function.update_of_ne hxu]; exact hα.1 x hx
      · intro x hx y hy hxy
        by_cases hxv : x = v₀
        · subst hxv
          rw [Function.update_of_ne huv₀.symm]
          by_cases hyu : y = u
          · subst hyu
            rw [Function.update_self]
            exact (hsafe (y, c) (List.mem_cons_self ..) hxy).symm
          · rw [Function.update_of_ne hyu]
            exact hα.2 x hx y hy hxy
        · by_cases hyv : y = v₀
          · subst hyv
            rw [Function.update_of_ne huv₀.symm]
            by_cases hxu : x = u
            · subst hxu
              rw [Function.update_self]
              exact hsafe (x, c) (List.mem_cons_self ..) hxy.symm
            · rw [Function.update_of_ne hxu]
              exact hα.2 x hx y hy hxy
          · exact hnext'.2 x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
    refine LRecol.cons hα huH (ih hnext ?_)
    intro p hp hadj
    rw [Function.update_of_ne huv₀.symm]
    exact hsafe p (List.mem_cons_of_mem _ hp) hadj

/-- Lookahead lifting for Lemma 7: lift a recolouring of `H.erase v₀` to `H` while recolouring
the minimum vertex `v₀` at most `(m + d₀) / (d₀ + 1)` times, where `m` is the number of
neighbour-recolouring events. -/
private lemma lookahead_lift {n ℓ a : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {v₀ : Fin n}
    (hv₀ : v₀ ∈ H)
    (hmin : ∀ u ∈ H, v₀ ≤ u)
    (hfeas : outDeg G H v₀ + a + 1 ≤ (L v₀).card)
    (ha : outDeg G H v₀ + 1 ≤ a) :
    ∀ (steps : List (Fin n × Fin ℓ)) (α₀ β₀ : Fin n → Fin ℓ),
      IsProperOn G H L α₀ →
      LRecol G (H.erase v₀) L α₀ β₀ steps →
      ∃ (c_end : Fin ℓ) (out : List (Fin n × Fin ℓ)),
        LRecol G H L α₀ (Function.update β₀ v₀ c_end) out ∧
        (∀ x ∈ H.erase v₀, vCount out x = vCount steps x) ∧
        vCount out v₀ * (outDeg G H v₀ + 1) ≤
          (steps.filter (fun p => decide (G.Adj v₀ p.1))).length + outDeg G H v₀ := by
  intro steps
  induction hlen : steps.length using Nat.strong_induction_on generalizing steps with
  | ind k ih =>
    intro α₀ β₀ hα₀ hrec
    cases hrec with
    | nil _ =>
      refine ⟨α₀ v₀, [], ?_, fun _ _ => rfl, by simp [vCount]⟩
      rw [Function.update_eq_self]
      exact LRecol.nil hα₀
    | @cons α₀ β₀ u c rest hα'₀ hu hrest =>
      have huv₀ : u ≠ v₀ := (Finset.mem_erase.mp hu).1
      have huH : u ∈ H := (Finset.mem_erase.mp hu).2
      by_cases hconf : G.Adj v₀ u ∧ c = α₀ v₀
      · -- Conflict at `(u, c)`: pick a lookahead-safe colour `c*` for `v₀`.
        rcases hconf with ⟨hadju, rfl⟩
        let d₀ := outDeg G H v₀
        let forb : Finset (Fin ℓ) :=
          (((rest.filter (fun p => decide (G.Adj v₀ p.1))).take d₀).map Prod.snd).toFinset
        let curN : Finset (Fin ℓ) := (outN G H v₀).image α₀
        let bad : Finset (Fin ℓ) := forb ∪ curN ∪ {α₀ v₀}
        have hforb : forb.card ≤ d₀ := by
          calc forb.card ≤ (((rest.filter (fun p => decide (G.Adj v₀ p.1))).take d₀).map Prod.snd).length :=
                List.toFinset_card_le _
            _ = ((rest.filter (fun p => decide (G.Adj v₀ p.1))).take d₀).length := List.length_map _
            _ ≤ d₀ := List.length_take_le _ _
        have hcurN : curN.card ≤ d₀ := Finset.card_image_le
        have hbad : bad.card < (L v₀).card := by
          have h1 : bad.card ≤ forb.card + curN.card + 1 := by
            calc bad.card ≤ (forb ∪ curN).card + ({α₀ v₀} : Finset (Fin ℓ)).card := Finset.card_union_le _ _
              _ ≤ forb.card + curN.card + 1 := by
                have := Finset.card_union_le forb curN
                simp only [Finset.card_singleton]
                omega
          omega
        have hpos_avail : 0 < (L v₀ \ bad).card := by
          have := Finset.card_sdiff_add_card_inter (L v₀) bad
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := L v₀) (s₂ := bad))
          omega
        obtain ⟨cstar, hcstar⟩ := Finset.card_pos.mp hpos_avail
        rw [Finset.mem_sdiff] at hcstar
        rcases hcstar with ⟨hcstarL, hcstarBad⟩
        have hcstar_ne : cstar ≠ α₀ v₀ := fun h => hcstarBad (by simp [bad, h])
        have hcstar_curN : ∀ w ∈ outN G H v₀, α₀ w ≠ cstar := by
          intro w hw hEq
          exact hcstarBad (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨w, hw, hEq⟩)))
        have hcstar_forb : cstar ∉ forb := fun h =>
          hcstarBad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        -- Step 1: recolour `v₀` to `cstar`.
        have hstep_v0 : LRecol G H L α₀ (Function.update α₀ v₀ cstar) [(v₀, cstar)] := by
          refine LRecol.single hα₀ hv₀ hcstarL fun w hw hadjw => ?_
          have hlt : v₀ < w := lt_of_le_of_ne (hmin w hw) (fun h => G.loopless.irrefl v₀ (h ▸ hadjw))
          exact hcstar_curN w (Finset.mem_filter.mpr ⟨hw, hlt, hadjw⟩)
        -- Split `rest` into `pref ++ tail` with at most `d₀` neighbour steps in `pref`.
        obtain ⟨pref, tail, hsplit, hpref_le, hpref_or, hpref_mem⟩ :=
          list_split_at_k_filter (fun p : Fin n × Fin ℓ => decide (G.Adj v₀ p.1)) d₀ rest
        rw [hsplit] at hrest
        obtain ⟨γ, hpref_rec, htail_rec⟩ := LRecol.split_append hrest
        -- Update `v₀` to `cstar` in `hpref_rec` and `(u, α₀ v₀)`.
        have hrec_up : ∀ {α₁ β₁ : Fin n → Fin ℓ} {s : List (Fin n × Fin ℓ)},
            LRecol G (H.erase v₀) L α₁ β₁ s →
            LRecol G (H.erase v₀) L (Function.update α₁ v₀ cstar) (Function.update β₁ v₀ cstar) s := by
          intro α₁ β₁ s hs
          induction hs with
          | nil h1 =>
            refine LRecol.nil ⟨?_, ?_⟩
            · intro x hx
              rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]; exact h1.1 x hx
            · intro x hx y hy hxy
              rw [Function.update_of_ne (Finset.mem_erase.mp hx).1,
                  Function.update_of_ne (Finset.mem_erase.mp hy).1]
              exact h1.2 x hx y hy hxy
          | @cons α₁ γ₁ w c₁ st h1 hw _ ih1 =>
            have hwv : w ≠ v₀ := (Finset.mem_erase.mp hw).1
            refine LRecol.cons ⟨?_, ?_⟩ hw ?_
            · intro x hx
              rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]; exact h1.1 x hx
            · intro x hx y hy hxy
              rw [Function.update_of_ne (Finset.mem_erase.mp hx).1,
                  Function.update_of_ne (Finset.mem_erase.mp hy).1]
              exact h1.2 x hx y hy hxy
            · have hcomm : Function.update (Function.update α₁ v₀ cstar) w c₁ =
                  Function.update (Function.update α₁ w c₁) v₀ cstar :=
                Function.update_comm hwv.symm cstar c₁ α₁
              rw [hcomm]
              exact ih1
        have hup_pref : LRecol G (H.erase v₀) L (Function.update α₀ v₀ cstar)
            (Function.update γ v₀ cstar) ((u, α₀ v₀) :: pref) := by
          have h1 := hrec_up (LRecol.cons hα'₀ hu hpref_rec)
          exact h1
        have hsafe_pref : ∀ p ∈ (u, α₀ v₀) :: pref, G.Adj v₀ p.1 →
            p.2 ≠ Function.update α₀ v₀ cstar v₀ := by
          intro p hp hadjp
          rw [Function.update_self]
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hcstar_ne.symm
          · intro hEq
            have hp_filt : p ∈ pref.filter (fun q => decide (G.Adj v₀ q.1)) :=
              List.mem_filter.mpr ⟨hp, decide_eq_true hadjp⟩
            have hp_take := hpref_mem p hp_filt
            have : cstar ∈ forb := by
              rw [← hEq]
              exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hsplit ▸ hp_take, rfl⟩)
            exact hcstar_forb this
        have hrun_pref : LRecol G H L (Function.update α₀ v₀ cstar)
            (Function.update γ v₀ cstar) ((u, α₀ v₀) :: pref) :=
          LRecol.run_safe hv₀ hstep_v0.end_proper hup_pref hsafe_pref
        have hcomb1 : LRecol G H L α₀ (Function.update γ v₀ cstar)
            ((v₀, cstar) :: (u, α₀ v₀) :: pref) :=
          hstep_v0.trans hrun_pref
        have htail_up : LRecol G (H.erase v₀) L (Function.update γ v₀ cstar)
            (Function.update β₀ v₀ cstar) tail := hrec_up htail_rec
        rcases hpref_or with rfl | hpref_eq
        · -- `tail = []`, so `γ = β₀`.
          cases htail_rec with
          | nil _ =>
            refine ⟨cstar, (v₀, cstar) :: (u, α₀ v₀) :: pref, hcomb1, ?_, ?_⟩
            · intro x hx
              have hxv : x ≠ v₀ := (Finset.mem_erase.mp hx).1
              simp [vCount_cons, hxv.symm, hsplit]
            · have hv0_pref : vCount pref v₀ = 0 := by
                unfold vCount
                rw [List.filter_eq_nil_iff.mpr]
                · rfl
                · intro p hp; simp [(Finset.mem_erase.mp (hpref_rec.mem_H_of_mem p hp)).1]
              have hvc : vCount ((v₀, cstar) :: (u, α₀ v₀) :: pref) v₀ = 1 := by
                simp [vCount_cons, huv₀, hv0_pref]
              rw [hvc]
              simp [hadju]
        · -- `pref` has `d₀` neighbour steps, recurse on `tail`.
          have htail_lt : tail.length < k := by
            rw [← hlen, List.length_cons, hsplit, List.length_append]
            omega
          obtain ⟨c_end, out_tail, hrec_tail, hcnt_tail, hv0_tail⟩ :=
            ih tail.length htail_lt tail rfl (Function.update γ v₀ cstar)
              (Function.update β₀ v₀ cstar) hcomb1.end_proper htail_up
          have hupd_end : Function.update (Function.update β₀ v₀ cstar) v₀ c_end =
              Function.update β₀ v₀ c_end := by
            ext x; by_cases hx : x = v₀ <;> simp [hx]
          rw [hupd_end] at hrec_tail
          refine ⟨c_end, ((v₀, cstar) :: (u, α₀ v₀) :: pref) ++ out_tail,
            hcomb1.trans hrec_tail, ?_, ?_⟩
          · intro x hx
            have hxv : x ≠ v₀ := (Finset.mem_erase.mp hx).1
            rw [vCount_append, hcnt_tail x hx]
            simp only [vCount_cons, hxv.symm, ↓reduceIte, zero_add, hsplit, vCount_append]
            omega
          · have hv0_pref : vCount pref v₀ = 0 := by
              unfold vCount
              rw [List.filter_eq_nil_iff.mpr]
              · rfl
              · intro p hp; simp [(Finset.mem_erase.mp (hpref_rec.mem_H_of_mem p hp)).1]
            rw [vCount_append]
            have hvc1 : vCount ((v₀, cstar) :: (u, α₀ v₀) :: pref) v₀ = 1 := by
              simp [vCount_cons, huv₀, hv0_pref]
            rw [hvc1]
            have hfilt_eq : (((u, α₀ v₀) :: rest).filter (fun p => decide (G.Adj v₀ p.1))).length =
                1 + d₀ + (tail.filter (fun p => decide (G.Adj v₀ p.1))).length := by
              simp only [List.filter_cons, decide_eq_true hadju, ↓reduceIte, List.length_cons,
                hsplit, List.filter_append, List.length_append, hpref_eq]
              omega
            rw [hfilt_eq]
            dsimp only [d₀] at *
            nlinarith
      · -- No conflict at `(u, c)`: execute `(u, c)` directly and recurse on `rest`.
        have hstep_u : LRecol G H L α₀ (Function.update α₀ u c) [(u, c)] := by
          refine LRecol.run_safe hv₀ hα₀ (LRecol.cons hα'₀ hu (LRecol.nil hrest.start_proper)) ?_
          intro p hp hadjp
          rcases List.mem_singleton.mp hp with rfl
          intro heq
          exact hconf ⟨hadjp, heq⟩
        have hrest_lt : rest.length < k := by rw [← hlen, List.length_cons]; omega
        obtain ⟨c_end, out_rest, hrec_rest, hcnt_rest, hv0_rest⟩ :=
          ih rest.length hrest_lt rest rfl (Function.update α₀ u c) β₀ hstep_u.end_proper hrest
        refine ⟨c_end, (u, c) :: out_rest, hstep_u.trans hrec_rest, ?_, ?_⟩
        · intro x hx
          simp only [vCount_cons, hcnt_rest x hx]
        · simp only [vCount_cons, huv₀, ↓reduceIte, zero_add]
          have hle : (rest.filter (fun p => decide (G.Adj v₀ p.1))).length ≤
              (((u, c) :: rest).filter (fun p => decide (G.Adj v₀ p.1))).length := by
            rw [List.filter_cons]
            split <;> simp
          exact hv0_rest.trans (Nat.add_le_add_right hle _)

/-- Lemma 7 of Bousquet–Heinrich: when the palette `U` has size `≤ 2 * a`, any two `L`-colourings
of `H` can be transformed into each other while recolouring every vertex at most `U.card` times. -/
private lemma lemma7 {n ℓ a : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin ℓ)}
    {L : Fin n → Finset (Fin ℓ)} (hU : U.card ≤ 2 * a) :
    ∀ (H : Finset (Fin n)),
      (∀ x ∈ H, L x ⊆ U) →
      IsAFeasible G H L a →
      ∀ (α β : Fin n → Fin ℓ),
        IsProperOn G H L α →
        IsProperOn G H L β →
        (∀ u, u ∉ H → α u = β u) →
        ∃ steps, LRecol G H L α β steps ∧ ∀ x ∈ H, vCount steps x ≤ U.card := by
  intro H
  induction hcard : H.card using Nat.strong_induction_on generalizing H with
  | ind m ih =>
    intro hLU hfeas α β hα hβ hEq
    by_cases hne : H.Nonempty
    · let v₀ := H.min' hne
      have hv₀ : v₀ ∈ H := Finset.min'_mem H hne
      have hmin : ∀ u ∈ H, v₀ ≤ u := fun u hu => Finset.min'_le H u hu
      let H' := H.erase v₀
      have hcard' : H'.card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hv₀
      have hout_eq : ∀ x ∈ H', outN G H' x = outN G H x := by
        intro x hx
        ext y
        simp only [outN, H', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hy⟩, hlt, hadj⟩; exact ⟨hy, hlt, hadj⟩
        · rintro ⟨hy, hlt, hadj⟩
          have hyv : y ≠ v₀ := fun h => by
            subst h
            exact not_lt_of_ge (hmin x (Finset.mem_erase.mp hx).2) hlt
          exact ⟨⟨hyv, hy⟩, hlt, hadj⟩
      have hfeas' : IsAFeasible G H' L a := by
        intro x hx
        have h := hfeas x (Finset.mem_erase.mp hx).2
        unfold outDeg at h ⊢
        rw [hout_eq x hx]
        exact h
      let β' := Function.update β v₀ (α v₀)
      have hα' : IsProperOn G H' L α :=
        ⟨fun x hx => hα.1 x (Finset.mem_erase.mp hx).2,
         fun x hx y hy hxy => hα.2 x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy⟩
      have hβ' : IsProperOn G H' L β' := by
        refine ⟨?_, ?_⟩
        · intro x hx
          dsimp only [β']
          rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
          exact hβ.1 x (Finset.mem_erase.mp hx).2
        · intro x hx y hy hxy
          dsimp only [β']
          rw [Function.update_of_ne (Finset.mem_erase.mp hx).1,
              Function.update_of_ne (Finset.mem_erase.mp hy).1]
          exact hβ.2 x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy
      have hEq' : ∀ u, u ∉ H' → α u = β' u := by
        intro u hu
        by_cases huv : u = v₀
        · subst huv; simp [β']
        · have huH : u ∉ H := fun h => hu (Finset.mem_erase.mpr ⟨huv, h⟩)
          dsimp only [β']
          rw [Function.update_of_ne huv]
          exact hEq u huH
      obtain ⟨steps', hrec', hcnt'⟩ :=
        ih H'.card hcard' H' rfl (fun x hx => hLU x (Finset.mem_erase.mp hx).2) hfeas' α β' hα' hβ' hEq'
      have hLv₀_le : (L v₀).card ≤ U.card := Finset.card_le_card (hLU v₀ hv₀)
      have hfv₀ : outDeg G H v₀ + a + 1 ≤ (L v₀).card := hfeas v₀ hv₀
      have ha_ge : outDeg G H v₀ + 1 ≤ a := by omega
      obtain ⟨c_end, out, hout_rec, hout_cnt, hout_v0⟩ :=
        lookahead_lift hv₀ hmin hfv₀ ha_ge steps' α β' hα hrec'
      have hupd_β : Function.update β' v₀ c_end = Function.update β v₀ c_end := by
        ext x; by_cases hx : x = v₀ <;> simp [β', hx]
      rw [hupd_β] at hout_rec
      -- Final step: recolour `v₀` from `c_end` to `β v₀`.
      have hfinal : LRecol G H L (Function.update β v₀ c_end) β [(v₀, β v₀)] := by
        refine LRecol.cons hout_rec.end_proper hv₀ ?_
        have hback : Function.update (Function.update β v₀ c_end) v₀ (β v₀) = β := by
          ext x; by_cases hx : x = v₀ <;> simp [hx]
        rw [hback]
        exact LRecol.nil hβ
      refine ⟨out ++ [(v₀, β v₀)], hout_rec.trans hfinal, ?_⟩
      intro x hx
      by_cases hxv : x = v₀
      · subst hxv
        rw [vCount_append]
        have hvc1 : vCount [(v₀, β v₀)] v₀ = 1 := by simp [vCount_cons, vCount_nil]
        rw [hvc1]
        have hfilt_le : (steps'.filter (fun p => decide (G.Adj v₀ p.1))).length ≤
            outDeg G H v₀ * U.card := by
          rw [filter_adj_eq_sum_vCount hrec' v₀]
          have hsub_out : H'.filter (G.Adj v₀) ⊆ outN G H v₀ := by
            intro y hy
            simp only [H', outN, Finset.mem_filter, Finset.mem_erase] at hy ⊢
            exact ⟨hy.1.2, lt_of_le_of_ne (hmin y hy.1.2) hy.1.1.symm, hy.2⟩
          calc ∑ y ∈ H'.filter (G.Adj v₀), vCount steps' y
              ≤ ∑ y ∈ H'.filter (G.Adj v₀), U.card :=
                Finset.sum_le_sum fun y hy => hcnt' y (Finset.mem_filter.mp hy).1
            _ = (H'.filter (G.Adj v₀)).card * U.card := by simp
            _ ≤ (outN G H v₀).card * U.card := Nat.mul_le_mul_right _ (Finset.card_le_card hsub_out)
        have hU_ge : 2 * outDeg G H v₀ + 2 ≤ U.card := by omega
        nlinarith
      · rw [vCount_append]
        have hvc0 : vCount [(v₀, β v₀)] x = 0 := by simp [vCount_cons, vCount_nil, Ne.symm hxv]
        rw [hvc0, add_zero, hout_cnt x (Finset.mem_erase.mpr ⟨hxv, hx⟩)]
        exact hcnt' x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hab : α = β := funext fun u => hEq u (Finset.notMem_empty u)
      subst hab
      exact ⟨[], LRecol.nil hα, fun _ hx => (Finset.notMem_empty _ hx).elim⟩

private lemma lemma7_length {n ℓ a : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {U : Finset (Fin ℓ)} {L : Fin n → Finset (Fin ℓ)}
    (hLU : ∀ x ∈ H, L x ⊆ U) (hfeas : IsAFeasible G H L a) (hU : U.card ≤ 2 * a)
    {α β : Fin n → Fin ℓ} (hα : IsProperOn G H L α) (hβ : IsProperOn G H L β)
    (hEq : ∀ u, u ∉ H → α u = β u) :
    ∃ steps, LRecol G H L α β steps ∧ steps.length ≤ H.card * U.card := by
  obtain ⟨steps, hrec, hcnt⟩ := lemma7 hU H hLU hfeas α β hα hβ hEq
  refine ⟨steps, hrec, ?_⟩
  rw [length_eq_sum_vCount hrec]
  calc ∑ x ∈ H, vCount steps x ≤ ∑ _x ∈ H, U.card := Finset.sum_le_sum hcnt
    _ = H.card * U.card := by simp

/-! ### Full colour sets and greedy colourings -/

private def IsFull {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (L : Fin n → Finset (Fin ℓ)) (α : Fin n → Fin ℓ) (S : Finset (Fin ℓ)) : Prop :=
  ∀ x ∈ H, α x ∉ S → ∀ c ∈ L x, c ∈ S → ∃ y ∈ outN G H x, α y = c

private lemma isAFeasible_of_isFull {n ℓ a : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {α : Fin n → Fin ℓ} {S : Finset (Fin ℓ)}
    (hfeas : IsAFeasible G H L a) (hfull : IsFull G H L α S) :
    IsAFeasible G (H.filter (fun x => α x ∉ S)) (fun x => L x \ S) a := by
  intro x hx
  have hxH : x ∈ H := (Finset.mem_filter.mp hx).1
  have hxS : α x ∉ S := (Finset.mem_filter.mp hx).2
  have hsub : outN G (H.filter (fun y => α y ∉ S)) x ⊆ outN G H x := by
    intro y hy
    simp only [outN, Finset.mem_filter] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩
  have hmap : L x ∩ S ⊆ (outN G H x \ outN G (H.filter (fun y => α y ∉ S)) x).image α := by
    intro c hc
    rw [Finset.mem_inter] at hc
    obtain ⟨y, hy, rfl⟩ := hfull x hxH hxS c hc.1 hc.2
    refine Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy, ?_⟩, rfl⟩
    simp only [outN, Finset.mem_filter]
    intro hy'
    exact hy'.1.2 hc.2
  have hcard_inter : (L x ∩ S).card ≤
      (outN G H x).card - (outN G (H.filter (fun y => α y ∉ S)) x).card := by
    calc (L x ∩ S).card
        ≤ ((outN G H x \ outN G (H.filter (fun y => α y ∉ S)) x).image α).card :=
          Finset.card_le_card hmap
      _ ≤ (outN G H x \ outN G (H.filter (fun y => α y ∉ S)) x).card := Finset.card_image_le
      _ = (outN G H x).card - (outN G (H.filter (fun y => α y ∉ S)) x).card :=
          Finset.card_sdiff_of_subset hsub
  have hpart : (L x \ S).card + (L x ∩ S).card = (L x).card := Finset.card_sdiff_add_card_inter _ _
  have hfx := hfeas x hxH
  have hle : (outN G (H.filter (fun y => α y ∉ S)) x).card ≤ (outN G H x).card :=
    Finset.card_le_card hsub
  unfold outDeg at hfx ⊢
  dsimp only
  omega

/-- Greedy colouring on `H` avoiding `S` (with `S.card ≤ a`) and preferring `P` (making `P` full). -/
private lemma exists_greedy_avoiding_pref {n ℓ a : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} (hfeas : IsAFeasible G H L a)
    (S P : Finset (Fin ℓ)) (hS : S.card ≤ a) (hPS : Disjoint P S) (α₀ : Fin n → Fin ℓ) :
    ∃ γ : Fin n → Fin ℓ,
      IsProperOn G H L γ ∧
      (∀ x ∈ H, γ x ∉ S) ∧
      IsFull G H L γ P ∧
      (∀ u, u ∉ H → γ u = α₀ u) := by
  -- Build `γ` from `n - 1` down to `0` by induction on `k ≤ n` for suffix `{x ∈ H | n - k ≤ x}`.
  suffices h : ∀ k ≤ n,
      ∃ γ : Fin n → Fin ℓ,
        (∀ x ∈ H, n - k ≤ x.1 → γ x ∈ L x ∧ γ x ∉ S) ∧
        (∀ x ∈ H, ∀ y ∈ H, n - k ≤ x.1 → n - k ≤ y.1 → G.Adj x y → γ x ≠ γ y) ∧
        (∀ x ∈ H, n - k ≤ x.1 → γ x ∉ P → ∀ c ∈ L x, c ∈ P → ∃ y ∈ outN G H x, γ y = c) ∧
        (∀ u, u ∉ H → γ u = α₀ u) by
    obtain ⟨γ, h1, h2, h3, h4⟩ := h n le_rfl
    refine ⟨γ, ⟨fun x hx => (h1 x hx (by omega)).1,
      fun x hx y hy hxy => h2 x hx y hy (by omega) (by omega) hxy⟩,
      fun x hx => (h1 x hx (by omega)).2,
      fun x hx hxP c hc hcP => h3 x hx (by omega) hxP c hc hcP, h4⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨α₀, fun x _ hx => (by omega), fun x _ _ _ hx => (by omega),
      fun x _ hx => (by omega), fun _ _ => rfl⟩
  | succ k ih =>
    intro hkn
    obtain ⟨γ, h1, h2, h3, h4⟩ := ih (by omega)
    let i : Fin n := ⟨n - (k + 1), by omega⟩
    by_cases hiH : i ∈ H
    · let used : Finset (Fin ℓ) := (outN G H i).image γ
      have hused : used.card ≤ outDeg G H i := Finset.card_image_le
      -- Try `L i ∩ P \ used` first; else pick from `L i \ S \ used`.
      by_cases hPavail : ((L i ∩ P) \ used).Nonempty
      · obtain ⟨c, hc⟩ := hPavail
        rw [Finset.mem_sdiff, Finset.mem_inter] at hc
        have hcS : c ∉ S := Finset.disjoint_left.mp hPS hc.1.2
        refine ⟨Function.update γ i c, ?_, ?_, ?_, ?_⟩
        · intro x hx hxk
          by_cases hxi : x = i
          · subst hxi; simpa using ⟨hc.1.1, hcS⟩
          · rw [Function.update_of_ne hxi]
            exact h1 x hx (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega)
        · intro x hx y hy hxk hyk hxy
          by_cases hxi : x = i
          · subst hxi
            have hyi : y ≠ i := fun h => G.loopless.irrefl i (h ▸ hxy)
            have hlt : i < y := by
              rw [Fin.lt_def]; have : y.1 ≠ i.1 := fun h => hyi (Fin.ext h)
              dsimp [i] at this ⊢; omega
            rw [Function.update_self, Function.update_of_ne hyi]
            intro heq
            exact hc.2 (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hlt, hxy⟩, heq.symm⟩)
          · by_cases hyi : y = i
            · subst hyi
              have hlt : i < x := by
                rw [Fin.lt_def]; have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h)
                dsimp [i] at this ⊢; omega
              rw [Function.update_self, Function.update_of_ne hxi]
              intro heq
              exact hc.2 (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hlt, hxy.symm⟩, heq⟩)
            · rw [Function.update_of_ne hxi, Function.update_of_ne hyi]
              exact h2 x hx y hy
                (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega)
                (by have : y.1 ≠ i.1 := fun h => hyi (Fin.ext h); dsimp [i] at this; omega) hxy
        · intro x hx hxk hxP c' hc' hc'P
          by_cases hxi : x = i
          · subst hxi; simp [hc.1.2] at hxP
          · rw [Function.update_of_ne hxi] at hxP
            obtain ⟨y, hy, hyc⟩ := h3 x hx
              (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega) hxP c' hc' hc'P
            have hyi : y ≠ i := by
              intro h; subst h
              have hlt : x < i := (Finset.mem_filter.mp hy).2.1
              have : x.1 < i.1 := hlt
              dsimp [i] at this; omega
            exact ⟨y, hy, by rw [Function.update_of_ne hyi]; exact hyc⟩
        · intro u hu
          rw [Function.update_of_ne (by rintro rfl; exact hu hiH)]
          exact h4 u hu
      · -- No available colour in `P`; pick from `(L i \ S) \ used`.
        have hcard_avail : ((L i \ S) \ used).card ≥ 1 := by
          have h1' : (L i \ S).card + S.card ≥ (L i).card := by
            have := Finset.card_sdiff_add_card_inter (L i) S
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := L i) (s₂ := S))
            omega
          have h2' : ((L i \ S) \ used).card + used.card ≥ (L i \ S).card := by
            have := Finset.card_sdiff_add_card_inter (L i \ S) used
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := L i \ S) (s₂ := used))
            omega
          have hf := hfeas i hiH
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((L i \ S) \ used).card)
        rw [Finset.mem_sdiff, Finset.mem_sdiff] at hc
        refine ⟨Function.update γ i c, ?_, ?_, ?_, ?_⟩
        · intro x hx hxk
          by_cases hxi : x = i
          · subst hxi; simpa using hc.1
          · rw [Function.update_of_ne hxi]
            exact h1 x hx (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega)
        · intro x hx y hy hxk hyk hxy
          by_cases hxi : x = i
          · subst hxi
            have hyi : y ≠ i := fun h => G.loopless.irrefl i (h ▸ hxy)
            have hlt : i < y := by
              rw [Fin.lt_def]; have : y.1 ≠ i.1 := fun h => hyi (Fin.ext h)
              dsimp [i] at this ⊢; omega
            rw [Function.update_self, Function.update_of_ne hyi]
            intro heq
            exact hc.2 (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hlt, hxy⟩, heq.symm⟩)
          · by_cases hyi : y = i
            · subst hyi
              have hlt : i < x := by
                rw [Fin.lt_def]; have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h)
                dsimp [i] at this ⊢; omega
              rw [Function.update_self, Function.update_of_ne hxi]
              intro heq
              exact hc.2 (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hlt, hxy.symm⟩, heq⟩)
            · rw [Function.update_of_ne hxi, Function.update_of_ne hyi]
              exact h2 x hx y hy
                (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega)
                (by have : y.1 ≠ i.1 := fun h => hyi (Fin.ext h); dsimp [i] at this; omega) hxy
        · intro x hx hxk hxP c' hc' hc'P
          by_cases hxi : x = i
          · subst hxi
            have hc'used : c' ∈ used := by
              by_contra hnu
              exact hPavail ⟨c', Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hc', hc'P⟩, hnu⟩⟩
            obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hc'used
            have hyi : y ≠ i := ne_of_gt (Finset.mem_filter.mp hy).2.1
            exact ⟨y, hy, by rw [Function.update_of_ne hyi]; exact hyc⟩
          · rw [Function.update_of_ne hxi] at hxP
            obtain ⟨y, hy, hyc⟩ := h3 x hx
              (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega) hxP c' hc' hc'P
            have hyi : y ≠ i := by
              intro h; subst h
              have hlt : x < i := (Finset.mem_filter.mp hy).2.1
              have : x.1 < i.1 := hlt
              dsimp [i] at this; omega
            exact ⟨y, hy, by rw [Function.update_of_ne hyi]; exact hyc⟩
        · intro u hu
          rw [Function.update_of_ne (by rintro rfl; exact hu hiH)]
          exact h4 u hu
    · -- `i ∉ H`, so `γ` already works for `k + 1`.
      refine ⟨γ, ?_, ?_, ?_, h4⟩
      · intro x hx hxk
        have hxi : x ≠ i := fun h => hiH (h ▸ hx)
        exact h1 x hx (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega)
      · intro x hx y hy hxk hyk hxy
        have hxi : x ≠ i := fun h => hiH (h ▸ hx)
        have hyi : y ≠ i := fun h => hiH (h ▸ hy)
        exact h2 x hx y hy
          (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega)
          (by have : y.1 ≠ i.1 := fun h => hyi (Fin.ext h); dsimp [i] at this; omega) hxy
      · intro x hx hxk hxP c' hc' hc'P
        have hxi : x ≠ i := fun h => hiH (h ▸ hx)
        exact h3 x hx (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega)
          hxP c' hc' hc'P

/-- Recolouring all vertices in `A ⊆ H` one-by-one from `α` to `γ`, when `α` and `γ` already agree
on `H \ A`, `α` maps `A` into `S`, and `γ` avoids `S` on `H`. -/
private lemma recolor_subset_to_avoiding {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} {S : Finset (Fin ℓ)} {γ : Fin n → Fin ℓ}
    (hγ : IsProperOn G H L γ) (hγS : ∀ x ∈ H, γ x ∉ S) :
    ∀ (A : Finset (Fin n)), A ⊆ H →
      ∀ (α : Fin n → Fin ℓ),
        IsProperOn G H L α →
        (∀ x ∈ A, α x ∈ S) →
        (∀ x, x ∉ A → α x = γ x) →
        ∃ steps, LRecol G H L α γ steps ∧ steps.length ≤ A.card := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _ α hα _ hEq
    have : α = γ := funext fun x => hEq x (Finset.notMem_empty x)
    subst this
    exact ⟨[], LRecol.nil hα, le_rfl⟩
  | @insert v A hvA ih =>
    intro hsub α hα hAS hEq
    have hvH : v ∈ H := hsub (Finset.mem_insert_self v A)
    have hstep : LRecol G H L α (Function.update α v (γ v)) [(v, γ v)] := by
      refine LRecol.single hα hvH (hγ.1 v hvH) fun u hu hadj => ?_
      by_cases huA : u ∈ insert v A
      · have hαu : α u ∈ S := hAS u huA
        intro heq; exact hγS v hvH (heq ▸ hαu)
      · rw [hEq u huA]
        exact hγ.2 u hu v hvH hadj.symm
    obtain ⟨steps, hrec, hlen⟩ := ih (Finset.Subset.trans (Finset.subset_insert v A) hsub)
      (Function.update α v (γ v)) hstep.end_proper
      (fun x hx => by
        rw [Function.update_of_ne (by rintro rfl; exact hvA hx)]
        exact hAS x (Finset.mem_insert_of_mem hx))
      (fun x hx => by
        by_cases hxv : x = v
        · subst hxv; simp
        · rw [Function.update_of_ne hxv]
          exact hEq x (fun h => (Finset.mem_insert.mp h).elim hxv hx))
    refine ⟨(v, γ v) :: steps, hstep.trans hrec, ?_⟩
    rw [List.length_cons, Finset.card_insert_of_notMem hvA]
    omega

/-- Step 4 of Lemma 8: starting from a colouring `δ` on `H` that avoids `S'`, sweep from `n - 1`
down to `0` recolouring each vertex into `S'` whenever an `S'`-colour is available, producing a
colouring `α'` for which `S'` is full, in at most `H.card` steps. -/
private lemma greedy_fill_full {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {L : Fin n → Finset (Fin ℓ)} (S' : Finset (Fin ℓ))
    {δ : Fin n → Fin ℓ} (hδ : IsProperOn G H L δ) (hδS : ∀ x ∈ H, δ x ∉ S') :
    ∃ α' steps,
      LRecol G H L δ α' steps ∧
      IsFull G H L α' S' ∧
      steps.length ≤ H.card := by
  suffices h : ∀ k ≤ n,
      ∃ α' steps,
        LRecol G H L δ α' steps ∧
        (∀ x ∈ H, x.1 < n - k → α' x ∉ S') ∧
        (∀ x ∈ H, n - k ≤ x.1 → α' x ∉ S' → ∀ c ∈ L x, c ∈ S' → ∃ y ∈ outN G H x, α' y = c) ∧
        steps.length ≤ (H.filter (fun x => n - k ≤ x.1)).card by
    obtain ⟨α', steps, hrec, _, hfull, hlen⟩ := h n le_rfl
    refine ⟨α', steps, hrec, fun x hx => hfull x hx (by omega),
      hlen.trans (Finset.card_le_card (Finset.filter_subset _ _))⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨δ, [], LRecol.nil hδ, fun x hx _ => hδS x hx, fun x _ hx => (by omega), by simp⟩
  | succ k ih =>
    intro hkn
    obtain ⟨α', steps, hrec, hlow, hfull, hlen⟩ := ih (by omega)
    let i : Fin n := ⟨n - (k + 1), by omega⟩
    have hfilt_le : (H.filter (fun x => n - k ≤ x.1)).card + (if i ∈ H then 1 else 0) ≤
        (H.filter (fun x => n - (k + 1) ≤ x.1)).card := by
      by_cases hiH : i ∈ H
      · simp only [hiH, ↓reduceIte]
        have hsub : insert i (H.filter (fun x => n - k ≤ x.1)) ⊆
            H.filter (fun x => n - (k + 1) ≤ x.1) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_filter.mpr ⟨hiH, le_rfl⟩
          · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
        have hni : i ∉ H.filter (fun x => n - k ≤ x.1) := by
          simp only [Finset.mem_filter, i]; omega
        calc (H.filter (fun x => n - k ≤ x.1)).card + 1
            = (insert i (H.filter (fun x => n - k ≤ x.1))).card :=
              (Finset.card_insert_of_notMem hni).symm
          _ ≤ (H.filter (fun x => n - (k + 1) ≤ x.1)).card := Finset.card_le_card hsub
      · simp only [hiH, ↓reduceIte, add_zero]
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
    by_cases hiH : i ∈ H
    · by_cases havail : ∃ c ∈ L i ∩ S', ∀ y ∈ outN G H i, α' y ≠ c
      · obtain ⟨c, hc, hfree⟩ := havail
        rw [Finset.mem_inter] at hc
        have hstep : LRecol G H L α' (Function.update α' i c) [(i, c)] := by
          refine LRecol.single hrec.end_proper hiH hc.1 fun u hu hadj => ?_
          rcases lt_trichotomy u i with hlt | rfl | hgt
          · have hlt_val : u.1 < i.1 := hlt
            have : α' u ∉ S' := hlow u hu (by dsimp [i] at hlt_val; omega)
            intro heq; exact this (heq ▸ hc.2)
          · exact (G.loopless.irrefl i hadj).elim
          · exact hfree u (Finset.mem_filter.mpr ⟨hu, hgt, hadj⟩)
        refine ⟨Function.update α' i c, steps ++ [(i, c)], hrec.trans hstep, ?_, ?_, ?_⟩
        · intro x hx hlt
          have hxi : x ≠ i := fun h => by subst h; dsimp [i] at hlt; omega
          rw [Function.update_of_ne hxi]
          exact hlow x hx (by omega)
        · intro x hx hxk hxS c' hc' hc'S
          by_cases hxi : x = i
          · subst hxi; simp [hc.2] at hxS
          · rw [Function.update_of_ne hxi] at hxS
            obtain ⟨y, hy, hyc⟩ := hfull x hx
              (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega)
              hxS c' hc' hc'S
            have hyi : y ≠ i := by
              intro h; subst h
              have hlt : x < i := (Finset.mem_filter.mp hy).2.1
              have : x.1 < i.1 := hlt
              dsimp [i] at this; omega
            exact ⟨y, hy, by rw [Function.update_of_ne hyi]; exact hyc⟩
        · rw [List.length_append, List.length_singleton]
          simp only [hiH, ↓reduceIte] at hfilt_le
          omega
      · -- No `S'`-colour available for `i`: `i` is already saturated!
        push Not at havail
        refine ⟨α', steps, hrec, fun x hx hlt => hlow x hx (by omega), ?_, ?_⟩
        · intro x hx hxk hxS c' hc' hc'S
          by_cases hxi : x = i
          · subst hxi
            exact havail c' (Finset.mem_inter.mpr ⟨hc', hc'S⟩)
          · exact hfull x hx
              (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega)
              hxS c' hc' hc'S
        · simp only [hiH, ↓reduceIte] at hfilt_le; omega
    · refine ⟨α', steps, hrec, fun x hx hlt => hlow x hx (by omega), ?_, ?_⟩
      · intro x hx hxk hxS c' hc' hc'S
        have hxi : x ≠ i := fun h => hiH (h ▸ hx)
        exact hfull x hx (by have : x.1 ≠ i.1 := fun h => hxi (Fin.ext h); dsimp [i] at this; omega)
          hxS c' hc' hc'S
      · simp only [hiH, ↓reduceIte, add_zero] at hfilt_le; omega

/-! ### Recursive bound `B` and Lemmas 8, 9, 10 -/

private def B (a m : ℕ) : ℕ → ℕ
  | k =>
    if hle : k ≤ 2 * a then
      m * k
    else if ha : 0 < a then
      have : k - a < k := by omega
      let f := B a m (k - a)
      (2 * (m / a) + 3) * f + (2 * (m / a) + 1) * (2 * a + 2) * m + 2 * m
    else
      0
termination_by k => k

private lemma B_le_two_mul {a m k : ℕ} (h : k ≤ 2 * a) : B a m k = m * k := by
  unfold B; simp [h]

private lemma B_gt_two_mul {a m k : ℕ} (h : 2 * a < k) (ha : 0 < a) :
    B a m k = (2 * (m / a) + 3) * B a m (k - a) +
      (2 * (m / a) + 1) * (2 * a + 2) * m + 2 * m := by
  conv_lhs => unfold B
  have hnot : ¬ (k ≤ 2 * a) := by omega
  simp [hnot, ha]

private lemma B_mono_m {a k : ℕ} : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → B a m₁ k ≤ B a m₂ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m₁ m₂ hm
    by_cases hle : k ≤ 2 * a
    · rw [B_le_two_mul hle, B_le_two_mul hle]
      exact Nat.mul_le_mul_right k hm
    · by_cases ha : 0 < a
      · rw [B_gt_two_mul (m := m₁) (by omega) ha, B_gt_two_mul (m := m₂) (by omega) ha]
        have hsub : k - a < k := by omega
        have hih := ih (k - a) hsub hm
        have hdiv : m₁ / a ≤ m₂ / a := Nat.div_le_div_right hm
        have h1 : (2 * (m₁ / a) + 3) * B a m₁ (k - a) ≤ (2 * (m₂ / a) + 3) * B a m₂ (k - a) :=
          Nat.mul_le_mul (by omega) hih
        have h2 : (2 * (m₁ / a) + 1) * (2 * a + 2) * m₁ ≤
            (2 * (m₂ / a) + 1) * (2 * a + 2) * m₂ :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hm
        omega
      · unfold B; simp [hle, ha]

private lemma B_zero_m {a k : ℕ} : B a 0 k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hle : k ≤ 2 * a
    · rw [B_le_two_mul hle]; simp
    · by_cases ha : 0 < a
      · rw [B_gt_two_mul (by omega) ha, ih (k - a) (by omega)]
        simp
      · unfold B; simp [hle, ha]

/-- Helper: given `S₀ ⊆ U` with `S₀.card ≤ a ≤ U.card`, extend `S₀` to `S ⊆ U` with `S.card = a`. -/
private lemma exists_superset_card {α : Type*} [DecidableEq α] {U S₀ : Finset α} {a : ℕ}
    (hsub : S₀ ⊆ U) (hle : S₀.card ≤ a) (haU : a ≤ U.card) :
    ∃ S, S₀ ⊆ S ∧ S ⊆ U ∧ S.card = a := by
  have hdiff : a - S₀.card ≤ (U \ S₀).card := by
    rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨S₀ ∪ T, Finset.subset_union_left,
    Finset.union_subset hsub (hTU.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hTU), hTcard]
  omega

/-- Main inductive theorem combining Lemmas 7, 8, 9, and 10 of Bousquet–Heinrich (2019). -/
private lemma main_recolor_bound {n ℓ a : ℕ} (ha : 0 < a) (G : SimpleGraph (Fin n)) :
    ∀ (k : ℕ) (H : Finset (Fin n)) (U : Finset (Fin ℓ)) (L : Fin n → Finset (Fin ℓ)),
      U.card = k →
      (∀ x ∈ H, L x ⊆ U) →
      IsAFeasible G H L a →
      ∀ (α β : Fin n → Fin ℓ),
        IsProperOn G H L α →
        IsProperOn G H L β →
        (∀ u, u ∉ H → α u = β u) →
        ∃ steps, LRecol G H L α β steps ∧ steps.length ≤ B a H.card k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H U L hUk hLU hfeas α β hα hβ hEq
    by_cases hle : k ≤ 2 * a
    · -- Base case: Lemma 7.
      rw [B_le_two_mul hle]
      obtain ⟨steps, hrec, hlen⟩ := lemma7_length hLU hfeas (hUk.symm ▸ hle) hα hβ hEq
      exact ⟨steps, hrec, hUk ▸ hlen⟩
    · -- Inductive case: `k > 2 * a`.
      have hgt : 2 * a < k := by omega
      have hka_lt : k - a < k := by omega
      -- Helper 1: Given `α₁` with full `S ⊆ U` (`S.card = a`) and `γ` avoiding `S`,
      -- recolour `α₁ → γ` in `≤ B a H'.card (k - a) + H'.card` steps.
      have hRecolorToAvoiding :
          ∀ {H' : Finset (Fin n)} {L' : Fin n → Finset (Fin ℓ)}
            {α₁ γ : Fin n → Fin ℓ} {S : Finset (Fin ℓ)},
            (∀ x ∈ H', L' x ⊆ U) →
            IsAFeasible G H' L' a →
            S ⊆ U → S.card = a →
            IsProperOn G H' L' α₁ →
            IsProperOn G H' L' γ →
            IsFull G H' L' α₁ S →
            (∀ x ∈ H', γ x ∉ S) →
            (∀ u, u ∉ H' → α₁ u = γ u) →
            ∃ steps, LRecol G H' L' α₁ γ steps ∧
              steps.length ≤ B a H'.card (k - a) + H'.card := by
        intro H' L' α₁ γ S hLU' hfeas' hSU hScard hα₁ hγ hfull hγS hEq'
        let Hsub := H'.filter (fun x => α₁ x ∉ S)
        let Lsub : Fin n → Finset (Fin ℓ) := fun x => L' x \ S
        have hfeas_sub := isAFeasible_of_isFull hfeas' hfull
        let γ_mid : Fin n → Fin ℓ := fun x => if x ∈ Hsub then γ x else α₁ x
        have hα₁_sub : IsProperOn G Hsub Lsub α₁ := by
          refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hα₁.1 x (Finset.mem_filter.mp hx).1,
            (Finset.mem_filter.mp hx).2⟩,
            fun x hx y hy hxy => hα₁.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy⟩
        have hγmid_sub : IsProperOn G Hsub Lsub γ_mid := by
          refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
          · simp only [γ_mid, hx, ↓reduceIte]
            exact Finset.mem_sdiff.mpr ⟨hγ.1 x (Finset.mem_filter.mp hx).1,
              hγS x (Finset.mem_filter.mp hx).1⟩
          · simp only [γ_mid, hx, hy, ↓reduceIte]
            exact hγ.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
        have hUsub_card : (U \ S).card = k - a := by
          rw [Finset.card_sdiff_of_subset hSU, hUk, hScard]
        obtain ⟨s1, hs1_rec, hs1_len⟩ := ih (k - a) hka_lt Hsub (U \ S) Lsub hUsub_card
          (fun x hx => Finset.sdiff_subset_sdiff (hLU' x (Finset.mem_filter.mp hx).1) (Finset.Subset.refl S))
          hfeas_sub α₁ γ_mid hα₁_sub hγmid_sub (fun u hu => by simp [γ_mid, hu])
        have hs1_lift : LRecol G H' L' α₁ γ_mid s1 := by
          refine LRecol.lift (Finset.filter_subset _ _) hα₁ ?_ hs1_rec
          intro x _ c hc
          rw [Finset.mem_sdiff] at hc
          refine ⟨hc.1, fun y hy _ => ?_⟩
          have hyS : α₁ y ∈ S := by
            by_contra hnot
            exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hnot⟩)
          intro heq; exact hc.2 (heq ▸ hyS)
        let A := H' \ Hsub
        obtain ⟨s2, hs2_rec, hs2_len⟩ := recolor_subset_to_avoiding hγ hγS A Finset.sdiff_subset
          γ_mid hs1_lift.end_proper
          (fun x hx => by
            have hxni : x ∉ Hsub := (Finset.mem_sdiff.mp hx).2
            simp only [γ_mid, hxni, ↓reduceIte]
            by_contra hnot
            exact hxni (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hnot⟩))
          (fun x hx => by
            by_cases hxHsub : x ∈ Hsub
            · simp [γ_mid, hxHsub]
            · have hxH' : x ∉ H' := fun h => hx (Finset.mem_sdiff.mpr ⟨h, hxHsub⟩)
              simp [γ_mid, hxHsub, hEq' x hxH'])
        refine ⟨s1 ++ s2, hs1_lift.trans hs2_rec, ?_⟩
        rw [List.length_append]
        have hBmono : B a Hsub.card (k - a) ≤ B a H'.card (k - a) :=
          B_mono_m (Finset.card_le_card (Finset.filter_subset _ _))
        have hAle : A.card ≤ H'.card := Finset.card_le_card Finset.sdiff_subset
        omega
      -- Helper 2 (Lemma 8): Swap full set `S → S'` on any `(H', L')` in `≤ B a H'.card (k - a) + (2*a + 2) * H'.card` steps.
      have hLemma8 :
          ∀ {H' : Finset (Fin n)} {L' : Fin n → Finset (Fin ℓ)}
            {α₁ : Fin n → Fin ℓ} {S S' : Finset (Fin ℓ)},
            (∀ x ∈ H', L' x ⊆ U) →
            IsAFeasible G H' L' a →
            S ⊆ U → S.card = a →
            S' ⊆ U → S'.card = a →
            IsProperOn G H' L' α₁ →
            IsFull G H' L' α₁ S →
            ∃ α₂ steps,
              LRecol G H' L' α₁ α₂ steps ∧
              IsFull G H' L' α₂ S' ∧
              steps.length ≤ B a H'.card (k - a) + (2 * a + 2) * H'.card := by
        intro H' L' α₁ S S' hLU' hfeas' hSU hScard hS'U hS'card hα₁ hfull
        let P := U \ (S ∪ S')
        have hPS : Disjoint P S :=
          Finset.disjoint_sdiff.symm.mono_right Finset.subset_union_left
        obtain ⟨γ, hγ, hγS, hγFullP, hγEq⟩ :=
          exists_greedy_avoiding_pref hfeas' S P (le_of_eq hScard) hPS α₁
        -- Step 2: recolour `α₁ → γ`.
        obtain ⟨s1, hs1_rec, hs1_len⟩ :=
          hRecolorToAvoiding hLU' hfeas' hSU hScard hα₁ hγ hfull hγS (fun u hu => (hγEq u hu).symm)
        -- Step 3: recolour `K = {x ∈ H' | γ x ∉ P}` to `δ` avoiding `S'` via Lemma 7.
        let K := H'.filter (fun x => γ x ∉ P)
        let LK : Fin n → Finset (Fin ℓ) := fun x => L' x \ P
        have hfeasK := isAFeasible_of_isFull hfeas' hγFullP
        have hLK_sub : ∀ x ∈ K, LK x ⊆ S ∪ S' := by
          intro x hx c hc
          rw [Finset.mem_sdiff] at hc
          have hcU : c ∈ U := hLU' x (Finset.mem_filter.mp hx).1 hc.1
          by_contra hnot
          exact hc.2 (Finset.mem_sdiff.mpr ⟨hcU, hnot⟩)
        obtain ⟨δ, hδK, hδS', _, hδEq⟩ :=
          exists_greedy_avoiding_pref hfeasK S' ∅ (le_of_eq hS'card) (Finset.disjoint_empty_left S') γ
        have hγK : IsProperOn G K LK γ := by
          refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hγ.1 x (Finset.mem_filter.mp hx).1,
            (Finset.mem_filter.mp hx).2⟩,
            fun x hx y hy hxy => hγ.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy⟩
        have hUK_card : (S ∪ S').card ≤ 2 * a := by
          have := Finset.card_union_le S S'; omega
        obtain ⟨s2, hs2_rec, hs2_len⟩ :=
          lemma7_length hLK_sub hfeasK hUK_card hγK hδK (fun u hu => (hδEq u hu).symm)
        have hs2_lift : LRecol G H' L' γ δ s2 := by
          refine LRecol.lift (Finset.filter_subset _ _) hγ ?_ hs2_rec
          intro x _ c hc
          rw [Finset.mem_sdiff] at hc
          refine ⟨hc.1, fun y hy _ => ?_⟩
          have hyP : γ y ∈ P := by
            by_contra hnot
            exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hnot⟩)
          intro heq; exact hc.2 (heq ▸ hyP)
        have hδS'_all : ∀ x ∈ H', δ x ∉ S' := by
          intro x hx
          by_cases hxK : x ∈ K
          · exact hδS' x hxK
          · rw [hδEq x hxK]
            have hxP : γ x ∈ P := by
              by_contra hnot
              exact hxK (Finset.mem_filter.mpr ⟨hx, hnot⟩)
            exact fun hS'x => (Finset.mem_sdiff.mp hxP).2 (Finset.mem_union_right _ hS'x)
        -- Step 4: greedy sweep into `S'`.
        obtain ⟨α₂, s3, hs3_rec, hα₂_full, hs3_len⟩ :=
          greedy_fill_full S' hs2_lift.end_proper hδS'_all
        refine ⟨α₂, (s1 ++ s2) ++ s3, (hs1_rec.trans hs2_lift).trans hs3_rec, hα₂_full, ?_⟩
        rw [List.length_append, List.length_append]
        have hKle : K.card ≤ H'.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hs2_bound : s2.length ≤ H'.card * (2 * a) :=
          hs2_len.trans (Nat.mul_le_mul hKle hUK_card)
        nlinarith
      -- Helper 3 (Lemma 9): Build a full set `S ⊆ U` of size `a` on `H` in
      -- `≤ (H.card / a) * (B a H.card (k - a) + (2 * a + 2) * H.card)` steps.
      have hLemma9 :
          ∀ {α₀ : Fin n → Fin ℓ}, IsProperOn G H L α₀ →
            ∃ (α₁ : Fin n → Fin ℓ) (S : Finset (Fin ℓ)) (steps : List (Fin n × Fin ℓ)),
              LRecol G H L α₀ α₁ steps ∧
              S ⊆ U ∧ S.card = a ∧
              IsFull G H L α₁ S ∧
              steps.length ≤ (H.card / a) * (B a H.card (k - a) + (2 * a + 2) * H.card) := by
        intro α₀ hα₀
        let Hlist := H.sort (· ≤ ·)
        have hHlen : Hlist.length = H.card := Finset.length_sort _
        have hHsorted : Hlist.Pairwise (· < ·) := ((Finset.sort_nodup H (· ≤ ·)).and (Finset.pairwise_sort H (· ≤ ·))).imp fun h => lt_of_le_of_ne h.2 h.1
        let Pref : ℕ → Finset (Fin n) := fun r => (Hlist.take r).toFinset
        let Lpref : ℕ → Fin n → Finset (Fin ℓ) := fun r x =>
          (L x).filter (fun c => ∀ y ∈ H \ Pref r, G.Adj x y → α₀ y ≠ c)
        have hPref_sub : ∀ r, Pref r ⊆ H := by
          intro r x hx
          have := List.mem_of_mem_take (List.mem_toFinset.mp hx)
          exact (Finset.mem_sort (· ≤ ·)).mp this
        have hPref_lt : ∀ r, ∀ x ∈ Pref r, ∀ y ∈ H \ Pref r, x < y := by
          intro r x hx y hy
          have hx_take : x ∈ Hlist.take r := List.mem_toFinset.mp hx
          have hy_Hlist : y ∈ Hlist := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mp hy).1
          have hy_ntake : y ∉ Hlist.take r := fun h => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr h)
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx_take
          have hi_r : i < r := by rw [List.length_take] at hi; omega
          have hi_len : i < Hlist.length := by rw [List.length_take] at hi; omega
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy_Hlist
          have hj_ge : r ≤ j := by
            by_contra hlt
            have h1 : j < (Hlist.take r).length := by rw [List.length_take]; omega
            have hmem : Hlist[j] ∈ Hlist.take r :=
              List.mem_iff_getElem.mpr ⟨j, h1, by simp⟩
            exact hy_ntake hmem
          rw [List.getElem_take]
          exact List.pairwise_iff_getElem.mp hHsorted i j hi_len hj (by omega)
        have hLpref_feas : ∀ r, IsAFeasible G (Pref r) (Lpref r) a := by
          intro r x hx
          have hxH : x ∈ H := hPref_sub r hx
          have hsub_out : outN G (Pref r) x ⊆ outN G H x := by
            intro y hy
            simp only [outN, Finset.mem_filter] at hy ⊢
            exact ⟨hPref_sub r hy.1, hy.2⟩
          have hrem : L x \ Lpref r x ⊆ (outN G H x \ outN G (Pref r) x).image α₀ := by
            intro c hc
            rw [Finset.mem_sdiff] at hc
            simp only [Lpref, Finset.mem_filter, not_and, not_forall, not_not] at hc
            obtain ⟨y, hy, hadj, hyc⟩ := hc.2 hc.1
            refine Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hyc⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hPref_lt r x hx y hy, hadj⟩
            · intro hmem; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mp hmem).1
          have hcard_rem : (L x \ Lpref r x).card ≤ (outN G H x).card - (outN G (Pref r) x).card := by
            calc (L x \ Lpref r x).card
                ≤ ((outN G H x \ outN G (Pref r) x).image α₀).card := Finset.card_le_card hrem
              _ ≤ (outN G H x \ outN G (Pref r) x).card := Finset.card_image_le
              _ = (outN G H x).card - (outN G (Pref r) x).card := Finset.card_sdiff_of_subset hsub_out
          have hpart : (L x \ Lpref r x).card + (Lpref r x).card = (L x).card := by
            have hsubL : Lpref r x ⊆ L x := Finset.filter_subset _ _
            rw [Finset.card_sdiff_of_subset hsubL]
            have := Finset.card_le_card hsubL
            omega
          have hf := hfeas x hxH
          have hle_out : (outN G (Pref r) x).card ≤ (outN G H x).card := Finset.card_le_card hsub_out
          unfold outDeg at hf ⊢
          omega
        -- Induction on step count `t`: reach prefix `min ((t + 1) * a) H.card` in `≤ t` Lemma 8 calls.
        have hIter : ∀ t : ℕ,
            ∃ (αt : Fin n → Fin ℓ) (S : Finset (Fin ℓ)) (steps : List (Fin n × Fin ℓ)),
              LRecol G H L α₀ αt steps ∧
              (∀ u, u ∉ Pref ((t + 1) * a) → αt u = α₀ u) ∧
              S ⊆ U ∧ S.card = a ∧
              IsFull G (Pref ((t + 1) * a)) (Lpref ((t + 1) * a)) αt S ∧
              steps.length ≤ t * (B a H.card (k - a) + (2 * a + 2) * H.card) := by
          intro t
          induction t with
          | zero =>
            have hcard_p : (Pref a).card ≤ a := by
              calc (Pref a).card ≤ (Hlist.take a).length := List.toFinset_card_le _
                _ ≤ a := List.length_take_le _ _
            have him_sub : (Pref a).image α₀ ⊆ U := by
              intro c hc
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
              exact hLU x (hPref_sub a hx) (hα₀.1 x (hPref_sub a hx))
            obtain ⟨S, himS, hSU, hScard⟩ :=
              exists_superset_card him_sub (Finset.card_image_le.trans hcard_p) (by omega)
            refine ⟨α₀, S, [], LRecol.nil hα₀, fun _ _ => rfl, hSU, hScard, ?_, by simp⟩
            intro x hx hxS
            simp only [zero_add, one_mul] at hx
            exact (hxS (himS (Finset.mem_image_of_mem α₀ hx))).elim
          | succ t ih_t =>
            obtain ⟨αt, S, steps_t, hrec_t, hEq_t, hSU, hScard, hfull_t, hlen_t⟩ := ih_t
            let r := (t + 1) * a
            let r' := (t + 2) * a
            let Chunk := Pref r' \ Pref r
            have hChunk_card : Chunk.card ≤ a := by
              have hsub_drop : Chunk ⊆ ((Hlist.drop r).take a).toFinset := by
                intro x hx
                rw [Finset.mem_sdiff] at hx
                have h1 : x ∈ Hlist.take r' := List.mem_toFinset.mp hx.1
                have h2 : x ∉ Hlist.take r := fun h => hx.2 (List.mem_toFinset.mpr h)
                have hsplit : Hlist.take r' = Hlist.take r ++ (Hlist.drop r).take a := by
                  have hr' : r' = r + a := by dsimp [r, r']; ring
                  rw [hr', List.take_add]
                rw [hsplit, List.mem_append] at h1
                exact List.mem_toFinset.mpr (h1.resolve_left h2)
              calc Chunk.card ≤ ((Hlist.drop r).take a).toFinset.card := Finset.card_le_card hsub_drop
                _ ≤ ((Hlist.drop r).take a).length := List.toFinset_card_le _
                _ ≤ a := List.length_take_le _ _
            have hChunk_im_sub : Chunk.image α₀ ⊆ U := by
              intro c hc
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
              have hxH := hPref_sub r' (Finset.mem_sdiff.mp hx).1
              exact hLU x hxH (hα₀.1 x hxH)
            obtain ⟨S', hChunkS', hS'U, hS'card⟩ :=
              exists_superset_card hChunk_im_sub (Finset.card_image_le.trans hChunk_card) (by omega)
            have hαt_pref : IsProperOn G (Pref r) (Lpref r) αt := by
              refine ⟨fun x hx => Finset.mem_filter.mpr ⟨hrec_t.end_proper.1 x (hPref_sub r hx),
                fun y hy hadj => ?_⟩,
                fun x hx y hy hxy => hrec_t.end_proper.2 x (hPref_sub r hx) y (hPref_sub r hy) hxy⟩
              rw [← hEq_t y (Finset.mem_sdiff.mp hy).2]
              exact hrec_t.end_proper.2 y (Finset.mem_sdiff.mp hy).1 x (hPref_sub r hx) hadj.symm
            obtain ⟨αt', s_swap, hswap_rec, hswap_full, hswap_len⟩ :=
              hLemma8 (fun x hx => (Finset.filter_subset _ _).trans (hLU x (hPref_sub r hx)))
                (hLpref_feas r) hSU hScard hS'U hS'card hαt_pref hfull_t
            have hswap_lift : LRecol G H L αt αt' s_swap := by
              refine LRecol.lift (hPref_sub r) hrec_t.end_proper ?_ hswap_rec
              intro x _ c hc
              rw [Finset.mem_filter] at hc
              refine ⟨hc.1, fun y hy hadj => ?_⟩
              rw [hEq_t y (Finset.mem_sdiff.mp hy).2]
              exact hc.2 y hy hadj
            have hEq_t' : ∀ u, u ∉ Pref r → αt' u = α₀ u := by
              intro u hu
              rw [hswap_rec.eq_outside u hu, hEq_t u hu]
            refine ⟨αt', S', steps_t ++ s_swap, hrec_t.trans hswap_lift,
              fun u hu => hEq_t' u (fun h => hu (by
                have hsub_rr' : Pref r ⊆ Pref r' := by
                  intro x hx
                  have := List.mem_toFinset.mp hx
                  exact List.mem_toFinset.mpr (List.take_subset_take_left _ (by dsimp [r, r']; exact Nat.mul_le_mul_right a (by omega)) this)
                exact hsub_rr' h)),
              hS'U, hS'card, ?_, ?_⟩
            · -- Show `IsFull G (Pref r') (Lpref r') αt' S'`.
              intro x hx hxS' c hc hcS'
              by_cases hxr : x ∈ Pref r
              · by_cases hcLr : c ∈ Lpref r x
                · obtain ⟨y, hy, hyc⟩ := hswap_full x hxr hxS' c hcLr hcS'
                  have hsub_rr' : Pref r ⊆ Pref r' := fun z hz =>
                    List.mem_toFinset.mpr (List.take_subset_take_left _ (by dsimp [r, r']; exact Nat.mul_le_mul_right a (by omega))
                      (List.mem_toFinset.mp hz))
                  exact ⟨y, Finset.mem_filter.mpr ⟨hsub_rr' (Finset.mem_filter.mp hy).1,
                    (Finset.mem_filter.mp hy).2⟩, hyc⟩
                · simp only [Lpref, Finset.mem_filter, not_and, not_forall, not_not] at hc hcLr
                  obtain ⟨y, hy, hadj, hyc⟩ := hcLr hc.1
                  have hy_in_r' : y ∈ Pref r' := by
                    by_contra hyn
                    exact hc.2 y (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, hyn⟩) hadj hyc
                  refine ⟨y, Finset.mem_filter.mpr ⟨hy_in_r', hPref_lt r x hxr y hy, hadj⟩, ?_⟩
                  rw [hEq_t' y (Finset.mem_sdiff.mp hy).2, hyc]
              · have hxChunk : x ∈ Chunk := Finset.mem_sdiff.mpr ⟨hx, hxr⟩
                have : αt' x ∈ S' := by
                  rw [hEq_t' x hxr]
                  exact hChunkS' (Finset.mem_image_of_mem α₀ hxChunk)
                exact (hxS' this).elim
            · rw [List.length_append]
              have hPr_le : (Pref r).card ≤ H.card := Finset.card_le_card (hPref_sub r)
              have hBmono : B a (Pref r).card (k - a) ≤ B a H.card (k - a) := B_mono_m hPr_le
              have hmul : (2 * a + 2) * (Pref r).card ≤ (2 * a + 2) * H.card :=
                Nat.mul_le_mul_left _ hPr_le
              have hstep_le : s_swap.length ≤ B a H.card (k - a) + (2 * a + 2) * H.card := by omega
              have : (t + 1) * (B a H.card (k - a) + (2 * a + 2) * H.card) =
                  t * (B a H.card (k - a) + (2 * a + 2) * H.card) +
                    (B a H.card (k - a) + (2 * a + 2) * H.card) := by ring
              omega
        -- Choose `t = H.card / a`: then `(t + 1) * a ≥ H.card`, so `Pref ((t + 1) * a) = H`!
        let t := H.card / a
        obtain ⟨α₁, S, steps, hrec, _, hSU, hScard, hfull, hlen⟩ := hIter t
        have hge : H.card ≤ (t + 1) * a := by
          have := Nat.lt_div_mul_add (a := H.card) ha
          dsimp only [t]; linarith
        have hPref_eq : Pref ((t + 1) * a) = H := by
          ext x
          simp only [Pref, List.mem_toFinset]
          rw [List.take_of_length_le (by omega : Hlist.length ≤ (t + 1) * a)]
          exact Finset.mem_sort (· ≤ ·)
        have hLpref_eq : Lpref ((t + 1) * a) = L := by
          funext x
          ext c
          simp only [Lpref, hPref_eq, Finset.mem_filter, Finset.sdiff_self, Finset.notMem_empty, false_implies, implies_true, and_true]
        rw [hPref_eq, hLpref_eq] at hfull
        exact ⟨α₁, S, steps, hrec, hSU, hScard, hfull, hlen⟩
      -- Lemma 10: combine Lemma 9 on `α` and `β`, Lemma 8 to align full sets, and greedy `γ`.
      obtain ⟨α', Sα, s_α, hsα_rec, hSαU, hSαcard, hα'_full, hsα_len⟩ := hLemma9 hα
      obtain ⟨β', Sβ, s_β, hsβ_rec, hSβU, hSβcard, hβ'_full, hsβ_len⟩ := hLemma9 hβ
      obtain ⟨β'', s_sw, hsw_rec, hβ''_full, hsw_len⟩ :=
        hLemma8 hLU hfeas hSβU hSβcard hSαU hSαcard hsβ_rec.end_proper hβ'_full
      obtain ⟨γ, hγ, hγSα, _, hγEq⟩ :=
        exists_greedy_avoiding_pref hfeas Sα ∅ (le_of_eq hSαcard) (Finset.disjoint_empty_left Sα) α
      obtain ⟨s_αγ, hsαγ_rec, hsαγ_len⟩ :=
        hRecolorToAvoiding hLU hfeas hSαU hSαcard hsα_rec.end_proper hγ hα'_full hγSα
          (fun u hu => by rw [hsα_rec.eq_outside u hu, hγEq u hu])
      obtain ⟨s_βγ, hsβγ_rec, hsβγ_len⟩ :=
        hRecolorToAvoiding hLU hfeas hSαU hSαcard hsw_rec.end_proper hγ hβ''_full hγSα
          (fun u hu => by rw [hsw_rec.eq_outside u hu, hsβ_rec.eq_outside u hu, ← hEq u hu, hγEq u hu])
      have hβ_to_γ : LRecol G H L β γ ((s_β ++ s_sw) ++ s_βγ) :=
        (hsβ_rec.trans hsw_rec).trans hsβγ_rec
      obtain ⟨s_rev, hrev_rec, hrev_len⟩ := hβ_to_γ.symm
      refine ⟨(s_α ++ s_αγ) ++ s_rev, (hsα_rec.trans hsαγ_rec).trans hrev_rec, ?_⟩
      rw [B_gt_two_mul hgt ha, List.length_append, List.length_append, hrev_len,
        List.length_append, List.length_append]
      nlinarith

/-! ### Closing bounds for `polynomial`, `connected`, and `many_colours` -/

private lemma B_one_poly :
    ∀ d : ℕ, ∃ C : ℕ, ∀ n : ℕ, B 1 n (d + 2) ≤ C * n ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
    refine ⟨2, fun n => ?_⟩
    rw [B_le_two_mul (by omega)]
    simp [Nat.mul_comm]
  | succ d ih =>
    rcases ih with ⟨C, hC⟩
    refine ⟨5 * C + 14, fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn; rw [B_zero_m]; simp
    · have hn1 : 1 ≤ n := by omega
      rw [B_gt_two_mul (by omega) (by omega : 0 < 1)]
      have hsub : d + 1 + 2 - 1 = d + 2 := by omega
      rw [hsub, Nat.div_one]
      have hpow_ge : n ^ 2 ≤ n ^ (d + 2) := Nat.pow_le_pow_right hn1 (by omega)
      have hpow_mul : n * n ^ (d + 1) = n ^ (d + 2) := by ring
      have hpow_le : n ^ (d + 1) ≤ n ^ (d + 2) := Nat.pow_le_pow_right hn1 (by omega)
      have hn_le : n ≤ n ^ 2 := by nlinarith
      have hih := hC n
      have h1 : (2 * n + 3) * B 1 n (d + 2) ≤ (2 * n + 3) * (C * n ^ (d + 1)) :=
        Nat.mul_le_mul_left _ hih
      have h2 : (2 * n + 3) * (C * n ^ (d + 1)) ≤ 5 * C * n ^ (d + 2) := by
        have : (2 * n + 3) * (C * n ^ (d + 1)) = 2 * C * (n * n ^ (d + 1)) + 3 * C * n ^ (d + 1) := by
          ring
        rw [this, hpow_mul]
        nlinarith
      nlinarith

/-- Direct `2 * n` recolouring when `3 * n ≤ ℓ` (pick `n` fresh colours avoiding `im(α) ∪ im(β)`). -/
private lemma reachableIn_three_mul {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (hℓ : 3 * n ≤ ℓ)
    {α β : Fin n → Fin ℓ} (hα : IsProper G α) (hβ : IsProper G β) :
    ReachableIn G α β (2 * n) := by
  let used : Finset (Fin ℓ) := Finset.univ.image α ∪ Finset.univ.image β
  have hused : used.card ≤ 2 * n := by
    calc used.card ≤ (Finset.univ.image α).card + (Finset.univ.image β).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin n)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * n := by simp; omega
  have hfree_card : n ≤ (Finset.univ \ used).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hfree_card
  let e : Fin n ≃ F := (Fintype.equivFinOfCardEq (by simp [hFcard])).symm
  let φ : Fin n → Fin ℓ := fun i => (e i).1
  have hφ_inj : Function.Injective φ := fun i j h => e.injective (Subtype.ext h)
  have hφ_not_α : ∀ i j, φ i ≠ α j := fun i j h =>
    (Finset.mem_sdiff.mp (hFsub (e i).2)).2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩))
  have hφ_not_β : ∀ i j, φ i ≠ β j := fun i j h =>
    (Finset.mem_sdiff.mp (hFsub (e i).2)).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩))
  let L : Fin n → Finset (Fin ℓ) := fun _ => Finset.univ
  have hαL : IsProperOn G Finset.univ L α := ⟨fun _ _ => Finset.mem_univ _, fun u _ v _ h => hα u v h⟩
  have hβL : IsProperOn G Finset.univ L β := ⟨fun _ _ => Finset.mem_univ _, fun u _ v _ h => hβ u v h⟩
  have hφL : IsProperOn G Finset.univ L φ := ⟨fun _ _ => Finset.mem_univ _,
    fun u _ v _ h heq => G.loopless.irrefl u (hφ_inj heq ▸ h)⟩
  -- Recolour `α → φ` in `≤ n` steps.
  have h1 : ∃ s₁, LRecol G Finset.univ L α φ s₁ ∧ s₁.length ≤ n := by
    have hsub := recolor_subset_to_avoiding (S := Finset.univ.image α) hφL
      (fun x _ hx => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
        exact hφ_not_α x j hj.symm)
      Finset.univ (Finset.Subset.refl _) α hαL (fun x _ => Finset.mem_image_of_mem α (Finset.mem_univ x))
      (fun x hx => (hx (Finset.mem_univ x)).elim)
    simpa using hsub
  -- Recolour `φ → β` in `≤ n` steps.
  have h2 : ∃ s₂, LRecol G Finset.univ L φ β s₂ ∧ s₂.length ≤ n := by
    have hsub := recolor_subset_to_avoiding (S := F) hβL
      (fun x _ hx => (Finset.mem_sdiff.mp (hFsub hx)).2
        (Finset.mem_union_right _ (Finset.mem_image_of_mem β (Finset.mem_univ x))))
      Finset.univ (Finset.Subset.refl _) φ hφL (fun x _ => (e x).2)
      (fun x hx => (hx (Finset.mem_univ x)).elim)
    simpa using hsub
  obtain ⟨s₁, hs₁, hl₁⟩ := h1
  obtain ⟨s₂, hs₂, hl₂⟩ := h2
  have htot := (hs₁.trans hs₂).toReachableIn
  exact reachableIn_mono htot (by rw [List.length_append]; omega)

end Proof

/--
Bousquet and Heinrich [BH19] proved a polynomial bound: $O(n^{d+1})$ recolouring steps suffice.
-/
theorem cereceda_conjecture.variants.polynomial :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ (d + 1)) := by
  intro d
  obtain ⟨C, hC⟩ := B_one_poly d
  refine ⟨C, fun n G hG α β hα hβ => ?_⟩
  obtain ⟨e, he⟩ := exists_degeneracy_ordering G hG
  refine reachableIn_comap e ?_
  let G' := G.comap e
  let L : Fin n → Finset (Fin (d + 2)) := fun _ => Finset.univ
  have hfeas : IsAFeasible G' Finset.univ L 1 := by
    intro x _
    simp only [L, Finset.card_univ, Fintype.card_fin]
    have : outDeg G' Finset.univ x ≤ d := he x
    omega
  have hα' : IsProperOn G' Finset.univ L (α ∘ e) :=
    ⟨fun _ _ => Finset.mem_univ _, fun u _ v _ huv => isProper_comap e hα u v huv⟩
  have hβ' : IsProperOn G' Finset.univ L (β ∘ e) :=
    ⟨fun _ _ => Finset.mem_univ _, fun u _ v _ huv => isProper_comap e hβ u v huv⟩
  obtain ⟨steps, hrec, hlen⟩ := main_recolor_bound (a := 1) (by omega) G' (d + 2) Finset.univ
    Finset.univ L (by simp) (fun _ _ => Finset.Subset.refl _) hfeas (α ∘ e) (β ∘ e) hα' hβ'
    (fun _ hu => (hu (Finset.mem_univ _)).elim)
  refine reachableIn_mono hrec.toReachableIn ?_
  have hB := hC n
  simp only [Finset.card_univ, Fintype.card_fin] at hlen hB
  exact hlen.trans hB

/--
Any two proper $(d+2)$-colourings of a $d$-degenerate graph are joined by some sequence of
recolouring steps.
-/
theorem cereceda_conjecture.variants.connected :
    ∀ (d n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ∃ m, ReachableIn G α β m := by
  intro d n G hG α β hα hβ
  obtain ⟨C, hC⟩ := cereceda_conjecture.variants.polynomial d
  exact ⟨C * n ^ (d + 1), hC n G hG α β hα hβ⟩

/--
Bousquet and Heinrich [BH19, Theorem 1] proved that $O(n^2)$ recolouring steps suffice when the
number $\ell$ of colours is at least $(3d+3)/2$. The constant is uniform: it depends on neither
$d$ nor $\ell$.
-/
theorem cereceda_conjecture.variants.many_colours :
    ∃ C : ℕ, ∀ d ℓ : ℕ, 3 * d + 3 ≤ 2 * ℓ → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsDegenerate d → ∀ α β : Fin n → Fin ℓ, IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ 2) := by
  refine ⟨40, fun d ℓ hdℓ n G hG α β hα hβ => ?_⟩
  by_cases hn : n = 0
  · subst hn
    have hab : α = β := funext fun i => i.elim0
    subst hab
    exact ⟨fun _ => α, rfl, rfl, fun _ => hα, fun i => i.elim0⟩
  by_cases h3n : 3 * n ≤ ℓ
  · exact reachableIn_mono (reachableIn_three_mul G h3n hα hβ) (by nlinarith)
  · -- Here `ℓ < 3 * n`, `a = ℓ - d - 1 ≥ 1`, and `ℓ ≤ 3 * a`.
    let a := ℓ - d - 1
    have ha : 0 < a := by omega
    have hℓ_le : ℓ ≤ 3 * a := by omega
    have ha_lt : a < 3 * n := by omega
    obtain ⟨e, he⟩ := exists_degeneracy_ordering G hG
    refine reachableIn_comap e ?_
    let G' := G.comap e
    let L : Fin n → Finset (Fin ℓ) := fun _ => Finset.univ
    have hfeas : IsAFeasible G' Finset.univ L a := by
      intro x _
      simp only [L, Finset.card_univ, Fintype.card_fin]
      have : outDeg G' Finset.univ x ≤ d := he x
      omega
    have hα' : IsProperOn G' Finset.univ L (α ∘ e) :=
      ⟨fun _ _ => Finset.mem_univ _, fun u _ v _ huv => isProper_comap e hα u v huv⟩
    have hβ' : IsProperOn G' Finset.univ L (β ∘ e) :=
      ⟨fun _ _ => Finset.mem_univ _, fun u _ v _ huv => isProper_comap e hβ u v huv⟩
    obtain ⟨steps, hrec, hlen⟩ := main_recolor_bound ha G' ℓ Finset.univ Finset.univ L
      (by simp) (fun _ _ => Finset.Subset.refl _) hfeas (α ∘ e) (β ∘ e) hα' hβ'
      (fun _ hu => (hu (Finset.mem_univ _)).elim)
    refine reachableIn_mono hrec.toReachableIn ?_
    simp only [Finset.card_univ, Fintype.card_fin] at hlen
    refine hlen.trans ?_
    by_cases h2a : ℓ ≤ 2 * a
    · rw [B_le_two_mul h2a]
      nlinarith
    · rw [B_gt_two_mul (by omega) ha, B_le_two_mul (by omega : ℓ - a ≤ 2 * a)]
      have hdiv_mul : (n / a) * a ≤ n := Nat.div_mul_le_self n a
      have hdiv_le : n / a ≤ n := Nat.div_le_self n a
      have hn1 : 1 ≤ n := by omega
      have hℓa_le : ℓ - a ≤ 2 * a := by omega
      have hf_le : n * (ℓ - a) ≤ 2 * a * n := by nlinarith
      have hterm1 : (2 * (n / a) + 3) * (n * (ℓ - a)) ≤ 22 * n ^ 2 := by
        have h1a : (2 * (n / a) + 3) * (n * (ℓ - a)) ≤ (2 * (n / a) + 3) * (2 * a * n) :=
          Nat.mul_le_mul_left _ hf_le
        have h1b : (2 * (n / a) + 3) * (2 * a * n) = 4 * ((n / a) * a) * n + 6 * a * n := by ring
        nlinarith
      have hterm2 : (2 * (n / a) + 1) * (2 * a + 2) * n ≤ 16 * n ^ 2 := by
        have h2a' : (2 * (n / a) + 1) * (2 * a + 2) * n =
            4 * ((n / a) * a) * n + 4 * (n / a) * n + 2 * a * n + 2 * n := by ring
        nlinarith
      nlinarith

end CerecedaConjecture
