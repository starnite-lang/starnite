(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Tests of the C reader's preprocessor and parser on small inputs whose result is known. *)

open Stn_native
let failures = ref 0 and count = ref 0

let tok_str = function
  | Cpp.Ident s -> s
  | Cpp.IntLit (v, u, l) -> Printf.sprintf "%Lu%s%s" v (if u then "U" else "") (if l then "L" else "")
  | Cpp.FloatLit (v, f) -> Printf.sprintf "%g%s" v (if f then "f" else "")
  | Cpp.StrLit s -> Printf.sprintf "%S" s
  | Cpp.Punct s -> s
  | Cpp.Eof -> ""

let headers : (string * string) list ref = ref []

let tokens ?(defines = []) text =
  Cpp.preprocess ~defines ~include_text:(fun n -> List.assoc_opt n !headers) ~file:"test.c" text

(* the tokens after preprocessing, one space between them *)
let pp ?defines text =
  match tokens ?defines text with
  | toks -> String.concat " " (List.filter (( <> ) "") (Array.to_list (Array.map (fun t -> tok_str t.Cpp.tok) toks)))
  | exception Cpp.Error (msg, line) -> Printf.sprintf "ERROR line %d: %s" line msg

let check name got want =
  incr count;
  if got <> want then begin
    incr failures;
    Printf.printf "FAIL %s\n  got:  %s\n  want: %s\n" name got want
  end

let squeeze s =
  let b = Buffer.create (String.length s) in
  let sp = ref true in
  String.iter (fun c ->
      if c = ' ' || c = '\n' || c = '\t' then (if not !sp then Buffer.add_char b ' '; sp := true)
      else (Buffer.add_char b c; sp := false)) s;
  String.trim (Buffer.contents b)

(* a unit parsed and printed back, white space squeezed *)
let cp text =
  match Cparse.parse (tokens text) with
  | u -> squeeze (Cprint.to_string u)
  | exception Cpp.Error (msg, line) -> Printf.sprintf "CPP ERROR line %d: %s" line msg
  | exception Cparse.Error (msg, line) -> Printf.sprintf "PARSE ERROR line %d: %s" line msg

(* what is between the braces of f in "... void f(void) { BODY; }", [tail] characters dropped at the end *)
let body_of r tail =
  let pre = "void f(void) { " in
  let n = String.length pre in
  let rec find i = if i + n > String.length r then -1 else if String.sub r i n = pre then i else find (i + 1) in
  let i = find 0 in
  if i < 0 || String.length r < i + n + tail then r else String.sub r (i + n) (String.length r - i - n - tail)

let is_error s = String.length s >= 5 && (String.sub s 0 5 = "ERROR" || String.sub s 0 5 = "PARSE")

let () =
  (* ---- lexing ---- *)
  check "comments" (pp "a /* x \n y */ b // c\n d") "a b d";
  check "comment is a space" (pp "a/**/b") "a b";
  check "continuation inside a token" (pp "ab\\\ncd 12\\\n34") "abcd 1234";
  check "continuation, crlf" (pp "ab\\\r\ncd") "abcd";
  check "punctuators" (pp "a->b ++ -- << >> <= >= == != && || += -= *= /= %= <<= >>= &= |= ^= ... . , ; : ? ~ ! [ ] { } ( )")
    "a -> b ++ -- << >> <= >= == != && || += -= *= /= %= <<= >>= &= |= ^= ... . , ; : ? ~ ! [ ] { } ( )";
  check "longest punctuator" (pp "a+++b a<<=b a>>b a- -b a-->b") "a ++ + b a <<= b a >> b a - - b a -- > b";
  check "char literals" (pp "'a' '\\n' '\\0' '\\\\' '\\'' '\\x41' '\\101' '\\377' '\"'") "97 10 0 92 39 65 65 18446744073709551615 34";
  check "string escapes" (pp {|"a\n\t\\\"\'\0z" "\101\1012" "\x41g" "\342\202\254" "\7x"|})
    (Printf.sprintf "%S" "a\n\t\\\"'\000zAA2Ag\xe2\x82\xac\007x");
  check "string concatenation" (pp {|"ab" "cd" x "e" /* c */ "f"|}) {|"abcd" x "ef"|};
  check "string concatenation over macros" (pp "#define A \"x\"\n#define B(s) s \"z\"\nA \"y\" B(\"w\")") {|"xywz"|};
  check "not a comment in a string" (pp {|"/* a */" "// b"|}) {|"/* a */// b"|};
  check "unterminated string" (is_error (pp "\"abc\n\"") |> string_of_bool) "true";
  check "stray character" (is_error (pp "a @ b") |> string_of_bool) "true";

  (* ---- integer literals: C11 6.4.4.1 with int of 32 bits and long of 64 ---- *)
  let ty s = match (tokens s).(0).Cpp.tok with
    | Cpp.IntLit (v, u, l) -> Printf.sprintf "%Ld %s%s" v (if u then "unsigned " else "") (if l then "long" else "int")
    | Cpp.FloatLit (v, f) -> Printf.sprintf "%h %s" v (if f then "float" else "double")
    | _ -> "?" in
  check "int" (ty "0") "0 int";
  check "int max" (ty "2147483647") "2147483647 int";
  check "decimal past int" (ty "2147483648") "2147483648 long";
  check "decimal long max" (ty "9223372036854775807") "9223372036854775807 long";
  check "hex int" (ty "0x7fffffff") "2147483647 int";
  check "hex unsigned" (ty "0x80000000") "2147483648 unsigned int";
  check "hex unsigned max" (ty "0xFFFFFFFF") "4294967295 unsigned int";
  check "hex long" (ty "0x100000000") "4294967296 long";
  check "hex unsigned long" (ty "0xFFFFFFFFFFFFFFFF") "-1 unsigned long";
  check "hex long max" (ty "0x7FFFFFFFFFFFFFFF") "9223372036854775807 long";
  check "hex past long" (ty "0x8000000000000000") "-9223372036854775808 unsigned long";
  check "octal" (ty "0777") "511 int";
  check "octal unsigned" (ty "040000000000") "4294967296 long";
  check "octal unsigned int" (ty "020000000000") "2147483648 unsigned int";
  check "u" (ty "1u") "1 unsigned int";
  check "U past 32" (ty "4294967296U") "4294967296 unsigned long";
  check "u max" (ty "4294967295U") "4294967295 unsigned int";
  check "l" (ty "1l") "1 long";
  check "L" (ty "1L") "1 long";
  check "ll" (ty "1ll") "1 long";
  check "LL" (ty "1LL") "1 long";
  check "ul" (ty "1ul") "1 unsigned long";
  check "lu" (ty "1lu") "1 unsigned long";
  check "ULL" (ty "1ULL") "1 unsigned long";
  check "llU" (ty "1llU") "1 unsigned long";
  check "UL max" (ty "18446744073709551615UL") "-1 unsigned long";
  check "hex L" (ty "0xFFFFFFFFFFFFFFFFL") "-1 unsigned long";
  check "float" (ty "1.5") "0x1.8p+0 double";
  check "float f" (ty "1.5f") "0x1.8p+0 float";
  check "float F" (ty "2.F") "0x1p+1 float";
  check "float exp" (ty "1e3") "0x1.f4p+9 double";
  check "float exp sign" (ty "1.0000000000000001e+300") (Printf.sprintf "%h double" 1.0000000000000001e+300);
  check "float neg exp" (ty "25e-2") "0x1p-2 double";
  check "float dot first" (ty ".5") "0x1p-1 double";
  check "float exact" (ty "0.10000000000000001") (Printf.sprintf "%h double" 0.1);
  check "hex with e is an integer" (ty "0x1e") "30 int";
  check "bad suffix" (is_error (pp "1lul") |> string_of_bool) "true";
  check "bad digit" (is_error (pp "09") |> string_of_bool) "true";

  (* ---- object-like macros ---- *)
  check "object" (pp "#define A 1 + 2\nA * A") "1 + 2 * 1 + 2";
  check "empty object" (pp "#define E\na E b") "a b";
  check "chain" (pp "#define A B\n#define B C\n#define C 3\nA") "3";
  check "defined later" (pp "#define A B\nA\n#define B 1\nA") "B 1";
  check "self reference" (pp "#define v (_f->v)\nv; v") "( _f -> v ) ; ( _f -> v )";
  check "mutual reference" (pp "#define a b\n#define b a\na b") "a b";
  check "undef" (pp "#define v (_f->v)\nv\n#undef v\nv") "( _f -> v ) v";
  check "redefinition after undef" (pp "#define X 1\nX\n#undef X\n#define X 2\nX\n#undef X\nX") "1 2 X";
  check "redefinition without undef" (pp "#define X 1\n#define X 2\nX") "2";
  check "undef of nothing" (pp "#undef NEVER\nNEVER") "NEVER";
  check "predefined" (pp ~defines:["STN_DEBUG", "1"; "WORD", "unsigned long"] "STN_DEBUG WORD") "1 unsigned long";
  check "macro in the middle of a line is not a directive" (pp "a # define X 1\nX") "a # define X 1 X";
  check "define after a comment is a directive" (pp "/* c */ # define X 1\nX") "1";

  (* ---- function-like macros ---- *)
  check "function" (pp "#define F(x, y) ((x) + (y))\nF(1, 2)") "( ( 1 ) + ( 2 ) )";
  check "no parameters" (pp "#define F() 7\nF() F( )") "7 7";
  check "name without parenthesis" (pp "#define F(x) x\nF + F ; F") "F + F ; F";
  check "name at the end of the file" (pp "#define F(x) x\nF") "F";
  check "parenthesis on the next line" (pp "#define F(x) [x]\nF\n\n(1) F /* c */ (2)") "[ 1 ] [ 2 ]";
  check "arguments over lines" (pp "#define F(x, y) x y\nF(a,\n  b\n) c") "a b c";
  check "space before parenthesis is object-like" (pp "#define F (x) x\nF") "( x ) x";
  check "nested parentheses and commas" (pp "#define F(x, y) x | y\nF((a, b), g(c, (d, e)))") "( a , b ) | g ( c , ( d , e ) )";
  check "empty arguments" (pp "#define F(x, y) [x|y]\nF(,) F(a,) F(,b) F( , )") "[ | ] [ a | ] [ | b ] [ | ]";
  check "one empty argument" (pp "#define F(x) [x]\nF()") "[ ]";
  check "too many arguments" (is_error (pp "#define F(x) x\nF(1, 2)") |> string_of_bool) "true";
  check "too few arguments" (is_error (pp "#define F(x, y) x\nF(1)") |> string_of_bool) "true";
  check "unclosed arguments" (is_error (pp "#define F(x) x\nF(1") |> string_of_bool) "true";
  check "nested function-like" (pp "#define F(x) G(x, x)\n#define G(a, b) (a + b)\nF(F(1))") "( ( 1 + 1 ) + ( 1 + 1 ) )";
  check "argument is expanded first" (pp "#define ID(x) x\n#define TWO 2\nID(TWO) ID(ID(TWO))") "2 2";
  check "argument naming a function-like macro" (pp "#define APPLY(f, x) f(x)\n#define NEG(x) (-x)\nAPPLY(NEG, 1)") "( - 1 )";
  check "macro call made by rescanning with the rest of the file" (pp "#define F(x) [x]\n#define G F\nG(1) G (2)") "[ 1 ] [ 2 ]";
  check "self reference in an argument" (pp "#define v (_f->v)\n#define DROP(s) drop(s)\nDROP(v); DROP((v))")
    "drop ( ( _f -> v ) ) ; drop ( ( ( _f -> v ) ) )";
  check "self reference in a nested argument" (pp "#define v (_f->v)\n#define A(s) B(s)\n#define B(s) C(s) + s\n#define C(s) [s]\nA(v)")
    "[ ( _f -> v ) ] + ( _f -> v )";
  check "recursive function-like" (pp "#define F(x) F(x + 1)\nF(F(0))") "F ( F ( 0 + 1 ) + 1 )";
  check "parameter named like a macro" (pp "#define x 9\n#define F(x) x + 1\nF(2) x") "2 + 1 9";
  check "variadic" (pp "#define P(fmt, ...) printf(fmt, __VA_ARGS__)\nP(\"a\", 1, 2) P(\"b\",)") {|printf ( "a" , 1 , 2 ) printf ( "b" , )|};
  check "variadic alone" (pp "#define P(...) [__VA_ARGS__]\nP() P(1) P(1, 2)") "[ ] [ 1 ] [ 1 , 2 ]";
  check "macro defined inside another's use" (pp "#define A B\n#define B(x) <x>\nA(1)") "< 1 >";

  (* ---- ## ---- *)
  check "paste number and suffix" (pp "#define UINT64_C(x) x ## UL\n#define INT64_C(x) x ## L\nUINT64_C(0x00000000656e7544) INT64_C(5) UINT64_C(18446744073709551615)")
    "1701737796UL 5L 18446744073709551615UL";
  check "paste makes one token of type" (ty "#define UINT64_C(x) x ## UL\nUINT64_C(1)") "1 unsigned long";
  check "paste identifiers" (pp "#define N(T, n) T stn_add_##n(T a)\nN(int64_t, i64) N(uint8_t, u8)") "int64_t stn_add_i64 ( int64_t a ) uint8_t stn_add_u8 ( uint8_t a )";
  check "paste is not expanded first" (pp "#define TWO 2\n#define CAT(a, b) a ## b\nCAT(TWO, 3) CAT(x, TWO)") "TWO3 xTWO";
  check "paste through a second macro" (pp "#define TWO 2\n#define CAT(a, b) a ## b\n#define XCAT(a, b) CAT(a, b)\nXCAT(TWO, 3)") "23";
  check "paste result is rescanned" (pp "#define AB 5\n#define CAT(a, b) a ## b\nCAT(A, B)") "5";
  check "paste with empty" (pp "#define CAT(a, b) a ## b\nCAT(x,) CAT(,y) [CAT(,)]") "x y [ ]";
  check "paste chain" (pp "#define t(x,y,z) x ## y ## z\nint j[] = { t(1,2,3), t(,4,5), t(6,,7), t(8,9,), t(10,,), t(,11,), t(,,12), t(,,) };")
    "int j [ ] = { 123 , 45 , 67 , 89 , 10 , 11 , 12 , } ;";
  check "paste punctuators" (pp "#define CAT(a, b) a ## b\nx CAT(<, <) 1 CAT(-, >) y CAT(+, =) 2") "x << 1 -> y += 2";
  check "paste only the adjoining tokens" (pp "#define CAT(a, b) a ## b\nCAT(a b, c d)") "a bc d";
  check "paste in an object-like macro" (pp "#define X a ## b ## 1\nX") "ab1";
  check "paste digits to a name" (pp "#define V(n) v ## n\nV(12) V(1x)") "v12 v1x";
  check "paste of names is one new name, replaced if a macro" (pp "#define foobar 1\n#define foo foobar\n#define CAT(a, b) a ## b\nCAT(foo, bar)") "1";
  check "invalid paste" (is_error (pp "#define CAT(a, b) a ## b\nCAT(+, x)") |> string_of_bool) "true";
  check "paste float" (pp "#define F(x) x ## f\nF(1.5)") "1.5f";

  (* ---- # ---- *)
  check "stringify" (pp "#define S(x) #x\nS(hello) S(a + b) S() S(\"q\\n\") S(x1 y2)") {|"helloa+b\"q\\012\"x1 y2"|};
  check "stringify is not expanded" (pp "#define A 1\n#define S(x) #x\n#define XS(x) S(x)\nS(A) XS(A)") {|"A1"|};

  (* ---- the examples of C11 6.10.3.5 ---- *)
  check "C11 6.10.3.5 example 3"
    (pp "#define x 3\n#define f(a) f(x * (a))\n#undef x\n#define x 2\n#define g f\n#define z z[0]\n#define h g(~\n#define m(a) a(w)\n#define w 0,1\n#define t(a) a\n#define p() int\n#define q(x) x\n#define r(x,y) x ## y\n#define str(x) # x\nf(y+1) + f(f(z)) % t(t(g)(0) + t)(1);\ng(x+(3,4)-w) | h 5) & m\n(f)^m(m);\np() i[q()] = { q(1), r(2,3), r(4,), r(,5), r(,) };\nchar c[2][6] = { str(hello), str() };")
    (pp "f(2 * (y+1)) + f(2 * (f(2 * (z[0])))) % f(2 * (0)) + t(1);\nf(2 * (2+(3,4)-0,1)) | f(2 * (~ 5)) & f(2 * (0,1))^m(0,1);\nint i[] = { 1, 23, 4, 5, };\nchar c[2][6] = { \"hello\", \"\" };");
  check "C11 6.10.3.5 example 4, in part"
    (pp "#define debug(s, t) printf(\"x\" # s \"= %d, x\" # t \"= %s\", x ## s, x ## t)\n#define glue(a, b) a ## b\n#define xglue(a, b) glue(a, b)\n#define HIGHLOW \"hello\"\n#define LOW LOW \", world\"\ndebug(1, 2);\nglue(HIGH, LOW);\nxglue(HIGH, LOW)")
    {|printf ( "x1= %d, x2= %s" , x1 , x2 ) ; "hello" ; "hello, world"|};
  check "C11 6.10.3.5 example 7"
    (pp "#define debug(...) fprintf(stderr, __VA_ARGS__)\n#define showlist(...) puts(#__VA_ARGS__)\n#define report(test, ...) ((test)?puts(#test): printf(__VA_ARGS__))\ndebug(\"Flag\");\ndebug(\"X = %d\\n\", x);\nreport(x>y, \"x is %d but y is %d\", x, y);")
    {|fprintf ( stderr , "Flag" ) ; fprintf ( stderr , "X = %d\n" , x ) ; ( ( x > y ) ? puts ( "x>y" ) : printf ( "x is %d but y is %d" , x , y ) ) ;|};

  (* ---- conditionals ---- *)
  check "ifdef" (pp "#define A\n#ifdef A\n1\n#else\n2\n#endif\n#ifdef B\n3\n#else\n4\n#endif") "1 4";
  check "ifndef" (pp "#ifndef A\n1\n#endif\n#define A\n#ifndef A\n2\n#endif") "1";
  check "if arithmetic" (pp "#if (2 + 3) * 4 == 20 && 7 / 2 == 3 && 7 % 4 == 3 && (1 << 4) == 16 && (256 >> 4) == 16\nyes\n#endif") "yes";
  check "if precedence" (pp "#if 1 + 2 * 3 == 7 && (1 | 2 ^ 3 & 4) == 3 && 1 - 2 - 3 == -4 && 2 * 3 % 4 == 2\nyes\n#endif") "yes";
  check "if comparisons" (pp "#if 1 < 2 && 2 > 1 && 1 <= 1 && 1 >= 1 && 1 != 2 && !(1 == 2)\nyes\n#endif") "yes";
  check "if logical" (pp "#if 0 || 1\na\n#endif\n#if 1 && 0\nb\n#endif\n#if !0 && !!5 && ~0 == -1\nc\n#endif") "a c";
  check "if ternary" (pp "#if (1 ? 2 : 3) == 2 && (0 ? 2 : 3) == 3 && (1 ? 0 ? 4 : 5 : 6) == 5\nyes\n#endif") "yes";
  check "if short circuit" (pp "#if 0 && (1 / 0)\na\n#elif 1 || (1 / 0)\nb\n#endif\n#if 1 ? 1 : (1 / 0)\nc\n#endif") "b c";
  check "if division by zero" (is_error (pp "#if 1 / 0\n#endif") |> string_of_bool) "true";
  check "if unsigned" (pp "#if -1 < 0u\na\n#else\nb\n#endif\n#if -1 < 0\nc\n#endif\n#if 0xFFFFFFFFFFFFFFFF > 0 && 18446744073709551615u / 2 == 9223372036854775807\nd\n#endif") "b c d";
  check "if char" (pp "#if 'a' == 97 && '\\0' == 0\nyes\n#endif") "yes";
  check "if undefined name is 0" (pp "#if UNDEFINED\na\n#else\nb\n#endif\n#if UNDEFINED == 0\nc\n#endif") "b c";
  check "if macro" (pp "#define V 3\n#define W (V + 1)\n#if W == 4 && V * V == 9\nyes\n#endif") "yes";
  check "if function-like macro" (pp "#define AT_LEAST(a, b) ((a) >= (b))\n#if AT_LEAST(3, 2) && !AT_LEAST(1, 2)\nyes\n#endif") "yes";
  check "defined" (pp "#define A\n#define B 0\n#if defined A && defined(B) && !defined C && !defined(C)\nyes\n#endif") "yes";
  check "defined is not replaced" (pp "#define A B\n#if defined(A) && !defined(B)\nyes\n#endif") "yes";
  check "defined and values" (pp "#define ORDER 1234\n#define LITTLE 1234\n#define BIG 4321\n#if defined(ORDER) && ORDER == LITTLE\nle\n#elif defined(ORDER) && ORDER == BIG\nbe\n#else\n#error unknown\n#endif") "le";
  check "elif chain" (pp "#define N 3\n#if N == 1\na\n#elif N == 2\nb\n#elif N == 3\nc\n#elif N == 3\nd\n#else\ne\n#endif") "c";
  check "elif first" (pp "#if 1\na\n#elif 1\nb\n#else\nc\n#endif\nz") "a z";
  check "elif else" (pp "#if 0\na\n#elif 0\nb\n#else\nc\n#endif") "c";
  check "elif not evaluated after a kept group" (pp "#if 1\na\n#elif 1 / 0\nb\n#elif nonsense(\nc\n#endif") "a";
  check "nested" (pp "#if 1\n#if 0\na\n#else\nb\n#if 1\nc\n#endif\n#endif\nd\n#else\n#if 1\ne\n#endif\n#endif") "b c d";
  check "skipped group: nested conditionals" (pp "#if 0\n#if 1\na\n#else\nb\n#endif\n#elif 1\nc\n#endif\n#ifdef NO\n#ifndef NO\nx\n#elif 1\ny\n#else\nz\n#endif\n#else\nd\n#endif") "c d";
  check "skipped group: has_builtin" (pp "#if defined(__has_builtin)\n#  if __has_builtin(__builtin_unpredictable)\n#    define U(c) __builtin_unpredictable(c)\n#  endif\n#endif\n#ifndef U\n#  define U(c) (c)\n#endif\nU(1)") "( 1 )";
  check "skipped group: anything goes" (pp "#if 0\n#error no\n#nonsense\n' \" @ $ `\n#include \"nowhere.h\"\n#define X 1\n#if 1 / 0 (((\n#endif\n/* #endif\n#else */ \"#endif\n#endif\nX") "X";
  check "skipped group: comment over lines hides directives" (pp "#if 0\na /* \n#endif\n#else\n */ b\n#else\nc\n#endif") "c";
  check "skipped group: asm" (pp "#if defined(__clang__)\n    __asm__(\"cmpq %[down], %[up]\\n\\tcmovbeq %[up], %[down]\" : [down] \"+r\"(down) : [up] \"r\"(up) : \"cc\");\n    return (__int128)x;\n#else\n    return x;\n#endif") "return x ;";
  check "function-like use of an undefined name in a live #if is an error" (is_error (pp "#if __has_builtin(x)\n#endif") |> string_of_bool) "true";
  check "directives with spaces and comments" (pp "  #  define A 1 /* c */\n#   if A /* c\n d */\nyes\n# else // c\nno\n  #endif /* c */\n") "yes";
  check "error reached" (pp "a\n#error \"the Str layout\"\nb") "ERROR line 2: #error \"the Str layout\"";
  check "error not reached" (pp "#if 0\n#error no\n#endif\nok") "ok";
  check "missing endif" (is_error (pp "#if 1\na") |> string_of_bool) "true";
  check "missing endif, skipped" (is_error (pp "#if 0\na") |> string_of_bool) "true";
  check "stray endif" (is_error (pp "#endif") |> string_of_bool) "true";
  check "stray else" (is_error (pp "#else") |> string_of_bool) "true";
  check "unknown directive" (is_error (pp "#frobnicate") |> string_of_bool) "true";
  check "null directive" (pp "#\na\n  #  \nb") "a b";
  check "pragma" (pp "a\n    #pragma GCC unroll 4\n#pragma once ' \"\nb") "a b";

  (* ---- include ---- *)
  headers := ["g.h", "#ifndef G_H\n#define G_H\n#define G 1\nint g;\n#endif\n";
              "a.h", "#include <g.h>\n#define A(x) (x + G)\nint a;\n";
              "u.h", "int u"];
  check "include" (pp "#include \"a.h\"\nA(2)") "int g ; int a ; ( 2 + 1 )";
  check "include twice, guarded" (pp "#include <g.h>\n#include \"a.h\"\n#include <g.h>\nG") "int g ; int a ; 1";
  check "include of nothing known" (pp "#include <stdio.h>\n#include \"none.h\"\nx") "x";
  check "include without a last newline" (pp "#include \"u.h\"\n;") "int u ;";
  check "include in a skipped group" (pp "#if 0\n#include \"a.h\"\n#endif\nG") "G";
  check "include: an #if open at its end" (is_error (pp "#include \"bad.h\"\n" ) |> string_of_bool) "false";
  headers := ["bad.h", "#if 1\n"];
  check "include: an #if open at its end is an error" (is_error (pp "#include \"bad.h\"\n#endif\n" ) |> string_of_bool) "true";
  headers := [];

  (* ---- __FILE__, __LINE__, the lines of tokens ---- *)
  check "file and line" (pp "__FILE__ __LINE__\n\n__LINE__") {|"test.c" 1 3|};
  check "line in a macro" (pp "#define L __LINE__\n#define AT(x) x, __FILE__, __LINE__\n\nL AT(\n1\n)\nL") {|4 1 , "test.c" , 4 7|};
  check "line written in an argument" (pp "#define ID(x) x\n#define TWICE(x) ID(x) ID(x)\n\nID(\n__LINE__\n) TWICE(a\n __LINE__)") "5 a 7 a 7";
  check "line after a continuation" (pp "#define M a \\\n b \\\n c\n__LINE__ M\n__LINE__") "4 a b c 5";
  headers := ["h.h", "__FILE__ __LINE__\n#define HERE __FILE__\n"];
  check "file in an include" (pp "#include \"h.h\"\n__FILE__, HERE __LINE__") {|"h.h" 1 "test.c" , "test.c" 2|};
  headers := [];
  let lines text = String.concat " " (List.map (fun (t : Cpp.token) -> string_of_int t.Cpp.line) (Array.to_list (tokens text))) in
  check "token lines" (lines "a\nb c\n\n/* x\n y */ d\n") "1 2 2 5 6";
  check "token lines of a macro use" (lines "#define M(x) x + x\na\nM(\n b\n)\nc") "2 3 3 3 6 6";
  check "token lines after a block comment and a continuation" (lines "#define M \\\n 1\n/* a\n b */\nM x\ny") "5 5 6 6";
  check "token lines around a skipped group" (lines "a\n#if 0\nb\n/* c\n*/\n#else\nd\n#endif\ne") "1 7 9 9";

  (* ---- the runtime header's own shapes ---- *)
  let push = "#define STN_PUSH(pa, T, v) do {                                  \\\n        StnArray* stn_pa_ = *(pa);                               \\\n        if (__builtin_expect(stn_unique(stn_pa_) && stn_pa_->len < stn_pa_->cap, 1)) \\\n            ((T*)stn_pa_->data)[stn_pa_->len++] = (v);           \\\n        else { T stn_pv_ = (v); stn_array_push_slow((pa), &stn_pv_); } \\\n    } while (0)\n" in
  check "STN_PUSH" (pp (push ^ "STN_PUSH(&xs, int64_t, f(a, b));\nnext"))
    "do { StnArray * stn_pa_ = * ( & xs ) ; if ( __builtin_expect ( stn_unique ( stn_pa_ ) && stn_pa_ -> len < stn_pa_ -> cap , 1 ) ) ( ( int64_t * ) stn_pa_ -> data ) [ stn_pa_ -> len ++ ] = ( f ( a , b ) ) ; else { int64_t stn_pv_ = ( f ( a , b ) ) ; stn_array_push_slow ( ( & xs ) , & stn_pv_ ) ; } } while ( 0 ) ; next";
  let arith = "#define STN_ARITH(T, N)                                     \\\n    static inline T stn_add_##N(T a, T b, const char* f, int l, int c) {  \\\n        T r; if (__builtin_expect(__builtin_add_overflow(a, b, &r), 0)) stn_overflow(f, l, c); return r; } \\\n    static inline T stn_sub_##N(T a, T b, const char* f, int l, int c) {  \\\n        T r; if (__builtin_expect(__builtin_sub_overflow(a, b, &r), 0)) stn_overflow(f, l, c); return r; }\ntypedef long int64_t; typedef unsigned char uint8_t;\nvoid stn_overflow(const char* f, int l, int c);\nSTN_ARITH(int64_t, i64)\nSTN_ARITH(uint8_t, u8)\n" in
  let u = Cparse.parse (tokens arith) in
  check "STN_ARITH defines functions"
    (String.concat " " (List.filter_map (function
         | Cast.GFunc { fn_name; fn_body = Some _; fn_ret; fn_static = true; fn_attrs = [Cast.AInline]; fn_params = [("a", a); ("b", b); ("f", Cast.TPtr (Cast.TInt (1, true))); ("l", Cast.TInt (4, true)); ("c", _)]; fn_line; _ }
           when a = fn_ret && b = fn_ret ->
           Some (Printf.sprintf "%s:%s@%d" fn_name (Cprint.tystr fn_ret "") fn_line)
         | _ -> None) u.Cast.globals))
    "stn_add_i64:long@8 stn_sub_i64:long@8 stn_add_u8:unsigned char@9 stn_sub_u8:unsigned char@9";
  check "strlit macro" (ty "#define UINT64_C(x) x ## UL\n#define STN_STR_SHORT(le_w0, le_w1, be_w1, be_w0) ((StnStr){ .w0 = (le_w0), .w1 = (le_w1) })\n#define strlit83 STN_STR_SHORT(UINT64_C(0x000000000000005b), UINT64_C(0x0100000000000000), UINT64_C(0x015b000000000000), UINT64_C(0x0000000000000000))\n0 strlit83"
         |> fun _ -> pp "#define UINT64_C(x) x ## UL\n#define STN_STR_SHORT(le_w0, le_w1, be_w1, be_w0) ((StnStr){ .w0 = (le_w0), .w1 = (le_w1) })\n#define strlit83 STN_STR_SHORT(UINT64_C(0x000000000000005b), UINT64_C(0x0100000000000000), UINT64_C(0x015b000000000000), UINT64_C(0x0000000000000000))\nstrlit83")
    "( ( StnStr ) { . w0 = ( 91UL ) , . w1 = ( 72057594037927936UL ) } )";
  check "frame variables" (pp "#define v1955_x (_f->v1955_x)\n#define STN_STR_DROP(s) stn_str_drop(s)\nv1955_x = v1955_x + 1; STN_STR_DROP(v1955_x);\n#undef v1955_x\nint v1955_x;")
    "( _f -> v1955_x ) = ( _f -> v1955_x ) + 1 ; stn_str_drop ( ( _f -> v1955_x ) ) ; int v1955_x ;";

  (* ---- the parser: declarations ---- *)
  check "basic types" (cp "char a; signed char b; unsigned char c; short d; unsigned short e; int f; unsigned g; unsigned int h; long i; long long j; unsigned long k; unsigned long long l; float m; double n; _Bool o; long int p; short int q; int long unsigned r; signed s;")
    "char a; char b; unsigned char c; short d; unsigned short e; int f; unsigned g; unsigned h; long i; long j; unsigned long k; unsigned long l; float m; double n; unsigned char o; long p; short q; unsigned long r; int s;";
  check "qualifiers dropped" (cp "const int a; volatile int b; int *restrict c; const char *const d; register int e; static const unsigned long f = 1; extern int g; _Atomic int h; _Atomic(int) i;")
    "int a; int b; int *c; char *d; int e; static unsigned long f = 1; extern int g; int h; int i;";
  check "typedefs resolved" (cp "typedef unsigned long uint64_t; typedef uint64_t u, *up; typedef struct S* SP; u a; up b; SP c; const uint64_t d; typedef int T; typedef int T; T e;")
    "struct S; unsigned long a; unsigned long *b; struct S *c; unsigned long d; int e;";
  check "declarators" (cp "int *a, b, **c, d[3], *e[4], (*f)[5], g[2][3], h[];")
    "int *a; int b; int **c; int d[3]; int *e[4]; int (*f)[5]; int g[2][3]; int h[];";
  check "function pointers" (cp "void (*dup)(void* elem); unsigned char (*resume)(struct StnIter* self, void* out); int (*(*pp))(int); int *(*fp)(void); void (*arr[3])(int); int (*ret(int a))(char); void (*signal(int, void (*)(int)))(int);")
    "struct StnIter; void (*dup)(void *); unsigned char (*resume)(struct StnIter *, void *); int (**pp)(int); int *(*fp)(void); void (*arr[3])(int); int (*ret(int a))(char); void (*signal(int, void (*)(int)))(int);";
  check "function declarations" (cp "int f(void); int g(); int h(int, char*); int v(const char* fmt, ...); static inline long s(long x); _Noreturn void t(void); extern void e(int a[], int f(int), int n[3][4]);")
    "int f(void); int g(void); int h(int, char *); int v(char *fmt, ...); static inline long s(long x); _Noreturn void t(void); void e(int *a, int (*f)(int), int (*n)[4]);";
  check "other spellings of keywords" (cp "static __inline__ int a(void); static __inline int b(int *__restrict p, __const char *__restrict__ q); __extension__ typedef long long ll; ll c; int d __attribute((unused)); __signed__ char e; int f = __alignof__(double);")
    "static inline int a(void); static inline int b(int *p, char *q); long c; int d; char e; int f = _Alignof(double);";
  check "attributes" (cp "__attribute__((noinline)) static int a(void); static inline __attribute__((always_inline)) int b(void) { return 1; } __attribute__((hot)) __attribute__((unused, format(printf, 1, 2))) static int c(void); void d(void) __attribute__((noreturn)); static int e __attribute__((unused)) = 3; __attribute__((noinline, hot)) int f(void);")
    "static __attribute__((noinline)) int a(void); static inline __attribute__((always_inline)) int b(void) { return 1; } static __attribute__((hot)) int c(void); _Noreturn void d(void); static int e = 3; __attribute__((noinline)) __attribute__((hot)) int f(void);";
  check "struct" (cp "struct P { int x, y; char data[]; }; struct P p; struct Q; struct Q* q; struct Q { struct P p; struct Q* next; }; union U { int i; float f; } u;")
    "struct P; struct Q; union U; struct P { int x; int y; char data[]; }; struct Q { struct P p; struct Q *next; }; union U { int i; float f; }; struct P p; struct Q *q; union U u;";
  check "anonymous struct types" (cp "typedef struct { int a; } A; static struct { A h; long len; char data[29]; } obj = { { 1 }, 28, \"x\" }; A a;")
    "struct __anon1; struct __anon2; struct __anon1 { int a; }; struct __anon2 { struct __anon1 h; long len; char data[29]; }; static struct __anon2 obj = { { 1 }, 28, \"x\" }; struct __anon1 a;";
  check "anonymous members" (cp "typedef struct StnStr { union { const char* ptr; unsigned long w0; }; unsigned long w1; } StnStr; struct T { unsigned char tag; union { struct { long f0; } Some; struct { int a; struct { int b; }; }; } u; };")
    "union __anon2; struct __anon3; struct StnStr; struct T; struct __anon3 { long f0; }; union __anon2 { struct __anon3 Some; struct { int a; struct { int b; }; }; }; struct StnStr { union { char *ptr; unsigned long w0; }; unsigned long w1; }; struct T { unsigned char tag; union __anon2 u; };";
  check "struct defined in order of need" (cp "struct B; struct A { struct B* b; }; struct C { struct B b[2]; }; struct B { int x; };")
    "struct A; struct B; struct C; struct A { struct B *b; }; struct B { int x; }; struct C { struct B b[2]; };";
  check "alignas" (cp "struct A { long len; _Alignas(16) char data[]; }; void f(void) { _Alignas(16) char b[sizeof(struct A) + 3 * sizeof(long)]; _Alignas(4 * 2) int c; } static _Alignas(32) char g[64];")
    "struct A; struct A { long len; _Alignas(16) char data[]; }; void f(void) { _Alignas(16) char b[(sizeof(struct A) + (3 * sizeof(long)))]; _Alignas(8) int c; } static _Alignas(32) char g[64];";
  check "enum" (cp "enum { A, B = 3, C }; enum E { X = 1 << 2, Y, } e; enum E f(enum E x);")
    "enum { A, B = 3, C }; enum { X = (1 << 2), Y }; int e; int f(int x);";
  check "static assert" (cp "_Static_assert(sizeof(int) == 4 && (1, 2), \"a (message)\"); int a; void f(void) { _Static_assert(1, \"x\"); } struct S { int a; _Static_assert(1, \"y\"); };")
    "struct S; struct S { int a; }; int a; void f(void) { ; }";
  check "tentative definitions kept in order" (cp "typedef struct { int size; } Ops; static const Ops ops; int use(void) { return ops.size; } static const Ops ops = { 8 };")
    "struct __anon1; struct __anon1 { int size; }; static struct __anon1 ops; int use(void) { return ops.size; } static struct __anon1 ops = { 8 };";
  check "multiple declarators with initialisers" (cp "void f(void) { unsigned long w0 = 0, w1 = 0; long len, cap; int *p = 0, q = 1, r[2] = { 1, 2 }; }")
    "void f(void) { unsigned long w0 = 0; unsigned long w1 = 0; long len; long cap; int *p = 0; int q = 1; int r[2] = { 1, 2 }; }";
  check "typedef hidden by a variable" (cp "typedef int T; int f(T T) { return T * 2; } int g(void) { T a = 1; { int T = 2; a = (T) + a; a = T * a; } T b = (T)a; return b; } T h;")
    "int f(int T) { return (T * 2); } int g(void) { int a = 1; { int T = 2; (a = (T + a)); (a = (T * a)); } int b = ((int)a); return b; } int h;";
  check "typedef in a block" (cp "int f(void) { typedef long L; L a = 1; return (L)a; } int L;")
    "int f(void) { ; long a = 1; return ((long)a); } int L;";

  (* ---- the parser: expressions ---- *)
  let ex s = let r = cp ("void f(void) { " ^ s ^ "; }") in
    body_of r 3 in
  check "precedence: arithmetic" (ex "a + b * c - d / e % f") "((a + (b * c)) - ((d / e) % f))";
  check "precedence: shifts and comparisons" (ex "a << b + c < d >> e == f") "(((a << (b + c)) < (d >> e)) == f)";
  check "precedence: bitwise" (ex "a & b == c | d ^ e & f") "((a & (b == c)) | (d ^ (e & f)))";
  check "precedence: logical" (ex "a || b && c | d || e") "((a || (b && (c | d))) || e)";
  check "precedence: every level" (ex "a = b ? c || d && e | f ^ g & h == i < j << k + l * m : n, o")
    "((a = (b ? (c || (d && (e | (f ^ (g & (h == (i < (j << (k + (l * m)))))))))) : n)), o)";
  check "left associative" (ex "a - b - c; a / b / c; a << b << c; a < b < c; a == b != c; a, b, c")
    "((a - b) - c); ((a / b) / c); ((a << b) << c); ((a < b) < c); ((a == b) != c); ((a, b), c)";
  check "right associative" (ex "a = b = c; a += b -= c; a ? b : c ? d : e; a ? b ? c : d : e")
    "(a = (b = c)); (a += (b -= c)); (a ? b : (c ? d : e)); (a ? (b ? c : d) : e)";
  check "compound assignments" (ex "a += 1; a -= 1; a *= 1; a /= 1; a %= 1; a <<= 1; a >>= 1; a &= 1; a |= 1; a ^= 1")
    "(a += 1); (a -= 1); (a *= 1); (a /= 1); (a %= 1); (a <<= 1); (a >>= 1); (a &= 1); (a |= 1); (a ^= 1)";
  check "conditional middle is an expression" (ex "a ? b, c : d; a ? b = c : d") "(a ? (b, c) : d); (a ? (b = c) : d)";
  check "unary" (ex "-a; ~a; !a; *a; &a; +a; ++a; --a; a++; a--; - -a; !~a; -a++; *p++; ++*p; &*p; -a * b; !a == b")
    "(- a); (~ a); (! a); (* a); (& a); (+ a); (++ a); (-- a); (a++); (a--); (- (- a)); (! (~ a)); (- (a++)); (* (p++)); (++ (* p)); (& (* p)); ((- a) * b); ((! a) == b)";
  check "postfix" (ex "a.b->c[d](e, f).g++; f()(); a[b][c]; x->h.tag; (*p).q; f(a, (b, c))")
    "(a.b->c[d](e, f).g++); f()(); a[b][c]; x->h.tag; (* p).q; f(a, (b, c))";
  check "casts" (ex "(int)a; (long)(int)a; (unsigned char)d[i]; (void*)0; (char*)p + 1; (int)a * b; (int)-a; (int)*p; (int)&a; (int)~a; (int)!a; (int)a++; (int)sizeof(a); -(int)a; (const unsigned char*)f(&a, &b)")
    "((int)a); ((long)((int)a)); ((unsigned char)d[i]); ((void *)0); (((char *)p) + 1); (((int)a) * b); ((int)(- a)); ((int)(* p)); ((int)(& a)); ((int)(~ a)); ((int)(! a)); ((int)(a++)); ((int)sizeof(a)); (- ((int)a)); ((unsigned char *)f((& a), (& b)))";
  check "parenthesis that is not a cast" (ex "(a)(b); (a) + b; (a) - b; (a) * b; (a)[b]; (a)->b; (a).b; (a)++") "a(b); (a + b); (a - b); (a * b); a[b]; a->b; a.b; (a++)";
  check "cast to a pointer to a function" (cp "typedef struct StnClosure { void* code; } StnClosure; long g(StnClosure* f, long x) { return ((long (*)(StnClosure*, long))f->code)(f, x); }")
    "struct StnClosure; struct StnClosure { void *code; }; long g(struct StnClosure *f, long x) { return ((long (*)(struct StnClosure *, long))f->code)(f, x); }";
  check "sizeof" (ex "sizeof(int); sizeof(struct S*); sizeof a; sizeof(a); sizeof *a; sizeof a + 1; sizeof(int) * 2; sizeof(a)[0]; sizeof a->b; sizeof(long[4]); sizeof sizeof a; _Alignof(double)")
    "sizeof(int); sizeof(struct S *); sizeof(a); sizeof(a); sizeof((* a)); (sizeof(a) + 1); (sizeof(int) * 2); sizeof(a[0]); sizeof(a->b); sizeof(long [4]); sizeof(sizeof(a)); _Alignof(double)";
  check "offsetof" (ex "__builtin_offsetof(struct S, data); __builtin_offsetof(struct S, a.b) - 1") "__builtin_offsetof(struct S, data); (__builtin_offsetof(struct S, a.b) - 1)";
  check "compound literals" (cp "typedef struct { long a, b; } P; typedef struct { char* top; void* blk; } M; M m(char* t, void* b) { return (M){ t, b }; } long f(void) { P p = (P){ .a = 1, .b = (2) }; long x = (P){ 3, 4 }.b + ((P){ 5 }).a; long* q = (long[]){ 1, 2, 3 }; return x + q[0] + sizeof (P){ 0 }; }")
    "struct __anon1; struct __anon2; struct __anon1 { long a; long b; }; struct __anon2 { char *top; void *blk; }; struct __anon2 m(char *t, void *b) { return ((struct __anon2){ t, b }); } long f(void) { struct __anon1 p = ((struct __anon1){ .a = 1, .b = 2 }); long x = (((struct __anon1){ 3, 4 }).b + ((struct __anon1){ 5 }).a); long *q = ((long []){ 1, 2, 3 }); return ((x + q[0]) + sizeof(((struct __anon1){ 0 }))); }";
  check "initialisers" (cp "struct S { int a; struct { int b, c; } n; int arr[4]; }; struct S s = { .a = 1, .n.b = 2, .n = { 3, .c = 4 }, .arr = { [0] = 1, [2] = 3, }, }; int t[2][2] = { { 1, 2 }, { 3, 4 } }; int e[] = {}; int u[3] = { [1 + 1] = 5 }; char str[] = \"abc\";")
    "struct __anon1; struct S; struct __anon1 { int b; int c; }; struct S { int a; struct __anon1 n; int arr[4]; }; struct S s = { .a = 1, .n.b = 2, .n = { 3, .c = 4 }, .arr = { [0] = 1, [2] = 3 } }; int t[2][2] = { { 1, 2 }, { 3, 4 } }; int e[] = { }; int u[3] = { [(1 + 1)] = 5 }; char str[] = \"abc\";";
  check "literals" (ex "1; 1u; 1L; 1UL; 0x10; 'a'; '\\377'; 1.5; 1.5f; 2.0; 1e10; \"a\\n\\\"\\\\\\303\\251\" \"b\"; 18446744073709551615UL; 4294967296")
    "1; 1U; 1L; 1UL; 16; 97; (-1); 1.5; 1.5f; 2.0; 10000000000.0; \"a\\n\\\"\\\\\\303\\251b\"; 18446744073709551615UL; 4294967296L";
  check "statement expression refused" (is_error (cp "int f(void) { return ({ 1; }); }") |> string_of_bool) "true";

  (* ---- the parser: statements ---- *)
  let st s = let r = cp ("void f(void) { " ^ s ^ " }") in
    body_of r 2 in
  check "if" (st "if (a) b; if (a) b; else c; if (a) { b; } else if (c) d; else { e; }")
    "if (a) { b; } if (a) { b; } else { c; } if (a) { b; } else { if (c) { d; } else { e; } }";
  check "dangling else" (st "if (a) if (b) c; else d;") "if (a) { if (b) { c; } else { d; } }";
  check "loops" (st "while (a) b; do c; while (d); do { e; } while (0); for (;;) f; for (i = 0; i < n; i++) g; for (int i = 0, j = n; i < j; ++i, --j) { h; } for (long k = 0; ; ) break; for (; a; ) continue;")
    "while (a) { b; } do { c; } while (d); do { e; } while (0); for (;;) { f; } for ((i = 0); (i < n); (i++)) { g; } { int i = 0; int j = n; for (; (i < j); ((++ i), (-- j))) { h; } } for (long k = 0;;) { break; } for (; a;) { continue; }";
  check "switch" (st "switch (x->tag) { case 0: break; case 1: case 2: a; b; break; case 'c': goto l; default: return; } l: ;")
    "switch (x->tag) { case 0: break; case 1: case 2: a; b; break; case 99: goto l; default: return; } l: ;";
  check "labels" (st "goto _y1; a; _y1:; b; l2: l3: c; { end: } out: }" |> fun s -> s) (st "goto _y1; a; _y1: ; b; l2: l3: c; { end: ; } out: ; }");
  check "label before a closing brace" (st "{ goto e; e: } switch (a) { case 1: } switch (a) { default: }")
    "{ goto e; e: ; } switch (a) { case 1: ; } switch (a) { default: ; }";
  check "return" (st "return; return a + 1; return (void)0, b;") "return; return (a + 1); return (((void)0), b);";
  check "declarations among statements" (st "a; int b = a; b++; { long c; } struct { int x; } d = { 1 }; ;")
    "a; int b = a; (b++); { long c; } struct __anon1 d = { 1 }; ;";
  check "expression statement that starts with a parenthesis" (st "(void)p; (*f)(1); (a) = 1; (a)++;") "((void)p); (* f)(1); (a = 1); (a++);";

  (* ---- the tree itself, where the printer would hide a mistake ---- *)
  let u = Cparse.parse (tokens "typedef struct S { int a; } S;\nstatic int g(int x, char* s) {\n  switch (x) {\n    case 1:\n    case 2: return 1;\n    default:\n  }\n  l:\n  return 'a';\n}\nint h[sizeof(S) + 2];\n") in
  let open Cast in
  (match u.globals with
   | [GFunc f; GVar d] ->
     check "func fields" (Printf.sprintf "%s %b %d %d" f.fn_name f.fn_static f.fn_line (List.length f.fn_params)) "g true 2 2";
     (match f.fn_body with
      | Some { s = SBlock [{ s = SSwitch (_, { s = SBlock [c1; dflt]; _ }); sline = 3 }; { s = SLabel ("l", { s = SReturn (Some { e = EInt (97L, false, false); line = 9 }); sline = 9 }); sline = 8 }]; sline = 2 } ->
        (match c1.s, dflt.s with
         | SCase ({ e = EInt (1L, false, false); line = 4 }, { s = SCase ({ e = EInt (2L, _, _); _ }, { s = SReturn _; sline = 5 }); sline = 5 }), SDefault { s = SEmpty; _ } ->
           check "case nesting" "ok" "ok"
         | _ -> check "case nesting" "other" "ok")
      | _ -> check "function body shape" "other" "ok");
     (match d with
      | { dname = "h"; dty = TArray (TInt (4, true), Some { e = EBin (Add, { e = ESizeofT (TStruct "S"); _ }, { e = EInt (2L, false, false); _ }); _ }); dinit = None; dstorage = SNone; dalign = None; dline = 11; _ } ->
        check "array length kept as written" "ok" "ok"
      | _ -> check "array length kept as written" "other" "ok")
   | _ -> check "globals" "other" "ok");
  check "struct table" (match Hashtbl.find_opt u.structs "S" with Some { is_union = false; fields = Some [{ fname = Some "a"; fty = TInt (4, true); falign = None }] } -> "ok" | _ -> "other") "ok";
  let err s = match Cparse.parse (tokens s) with
    | _ -> "no error"
    | exception Cparse.Error (m, l) -> Printf.sprintf "%d: %s" l m in
  check "error: line and token" (err "int f(void) {\n  return 1 +;\n}") "2: expected an expression, at \";\"";
  check "error: missing semicolon" (err "int a\nint b;") "2: expected \";\" after a declaration, at \"int\"";
  check "error: unknown type" (err "foo_t x;") "1: expected a type, at \"foo_t\"";
  check "error: unclosed block" (err "void f(void) { a;") "1: a block is not closed, at the end of the file";
  check "error: bit-field" (err "struct S { int a : 3; };") "1: bit-fields are not supported, at \":\"";

  Printf.printf "%d checks, %d failed\n" !count !failures;
  if !failures > 0 then exit 1
