/-- 二重否定の除去 -/
example (P : Prop) : ¬¬ P → P := by
  -- ¬ ¬ P だと仮定する
  intro hn2p

  -- 排中律より、 P ∨ ¬ P が成り立つ
  by_cases h : P

  -- P が成り立つ場合は即座に証明が完了する
  · exact h
  -- P が成り立たない場合、 ¬¬ P
  · contradiction

/- 3.4.3 練習問題 -/
/-- 含意は「または」と否定で表せる -/
example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  constructor

  -- (P → Q) → ¬ P ∨ Q
  · by_cases ph : P
    · intro pq
      right
      exact pq ph
    · intro
      left
      exact ph

  -- ¬ P ∨ Q → (P → Q)
  · intro npq p
    cases npq
    case inl np => contradiction
    case inr q  => exact q

/-- ドモルガンの法則 -/
example (P Q : Prop) : ¬ (P ∧ Q) ↔ ¬ P ∨ ¬ Q := by
  constructor

  -- ¬ (P ∧ Q) → ¬ P ∨ ¬ Q
  · intro npq
    by_cases ph : P
    · right
      intro q
      exact npq ⟨ph, q⟩
    · left
      exact ph

  -- ¬ P ∨ ¬ Q → ¬ (P ∧ Q)
  · intro npnq ⟨p, q⟩
    cases npnq
    case inl np => exact np p
    case inr nq => exact nq q

/-- 対偶が元の命題と同値である -/
example (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  constructor

  -- (P → Q) → (¬ Q → ¬ P)
  · intro pq nq p
    exact nq (pq p)

  -- (¬ Q → ¬ P) → (P → Q)
  · intro nqnp p
    by_cases qh : Q
    · exact qh
    · cases (nqnp qh p)
