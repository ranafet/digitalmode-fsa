import CwIsFinite.DFA

inductive MorseSymbol
  | dit
  | dah
  | charSep
  | wordSep
  deriving DecidableEq

inductive MorseParserState
  | start
  | insideCode
  | afterSeparator
  | invalid
  deriving DecidableEq

/-- A conversation is one or more dit/dah runs, separated by single separators. -/
def scanMorse (previousWasMark : Bool) : List MorseSymbol → Bool
  | [] => previousWasMark
  | .dit :: rest => scanMorse true rest
  | .dah :: rest => scanMorse true rest
  | .charSep :: rest => previousWasMark && scanMorse false rest
  | .wordSep :: rest => previousWasMark && scanMorse false rest

def MorseConversation (input : List MorseSymbol) : Prop :=
  scanMorse false input = true

example : MorseConversation [.dit, .charSep, .dah, .wordSep, .dit] := by
  rfl

example : ¬ MorseConversation [.dit, .wordSep] := by
  simp [MorseConversation, scanMorse]

def morseTransition : MorseParserState → MorseSymbol → MorseParserState
  | .start, .dit => .insideCode
  | .start, .dah => .insideCode
  | .start, _ => .invalid
  | .insideCode, .dit => .insideCode
  | .insideCode, .dah => .insideCode
  | .insideCode, _ => .afterSeparator
  | .afterSeparator, .dit => .insideCode
  | .afterSeparator, .dah => .insideCode
  | .afterSeparator, _ => .invalid
  | .invalid, _ => .invalid

def morseConversationDFA : DFA MorseSymbol :=
  { State := MorseParserState
    states := [.start, .insideCode, .afterSeparator, .invalid]
    states_complete := by
      intro state
      cases state <;> simp
    start := .start
    transition := morseTransition
    accepting := fun state =>
      match state with
      | .insideCode => true
      | _ => false }

theorem morseParser_invalid (input : List MorseSymbol) :
    runAux morseTransition .invalid input = .invalid := by
  induction input with
  | nil => rfl
  | cons symbol rest ih =>
      cases symbol <;> simp [runAux, morseTransition, ih]

theorem morseStart_afterSeparator_equiv (input : List MorseSymbol) :
    runAux morseTransition .start input = .insideCode ↔
      runAux morseTransition .afterSeparator input = .insideCode := by
  induction input with
  | nil => simp [runAux]
  | cons symbol rest ih =>
      cases symbol <;>
        simp [runAux, morseTransition, morseParser_invalid]

theorem scanMorse_correct (input : List MorseSymbol) :
    (scanMorse false input = true ↔
        runAux morseTransition .start input = .insideCode) ∧
    (scanMorse true input = true ↔
        runAux morseTransition .insideCode input = .insideCode) := by
  induction input with
  | nil =>
      simp [scanMorse, runAux]
  | cons symbol rest ih =>
      rcases ih with ⟨ihStart, ihInsideCode⟩
      cases symbol <;>
        simp [scanMorse, runAux, morseTransition, ihStart, ihInsideCode,
          morseParser_invalid, morseStart_afterSeparator_equiv]

theorem morse_sequence_parsed_iff_valid (input : List MorseSymbol) :
    morseConversationDFA.run input = .insideCode ↔ MorseConversation input := by
  change runAux morseTransition .start input = .insideCode ↔
    scanMorse false input = true
  exact (scanMorse_correct input).1.symm

theorem morseConversation_correct (input : List MorseSymbol) :
    MorseConversation input ↔ morseConversationDFA.accepts input := by
  change scanMorse false input = true ↔
    (match runAux morseTransition .start input with
     | .insideCode => true
     | _ => false) = true
  rw [(scanMorse_correct input).1]
  cases runAux morseTransition .start input <;> simp

theorem morse_conversations_regular :
    IsRegular MorseConversation := by
  refine ⟨morseConversationDFA, ?_⟩
  intro input
  exact morseConversation_correct input
