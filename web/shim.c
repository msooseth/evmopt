#include <lean/lean.h>
#include <emscripten.h>
#include <stdlib.h>
#include <string.h>

lean_object* initialize_evm__opt_EvmOpt_Web(uint8_t builtin);
void lean_initialize_runtime_module(void);
void lean_io_mark_end_initialization(void);
lean_object* evmopt_blocks(lean_object*);
lean_object* evmopt_optimize_block(lean_object*, lean_object*);
lean_object* evmopt_rebuild(lean_object*, lean_object*);
lean_object* evmopt_retsize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);

// JS frees the result with _free
static char* take(lean_object* s) {
    char* r = strdup(lean_string_cstr(s));
    lean_dec(s);
    return r;
}

EMSCRIPTEN_KEEPALIVE int web_init(void) {
    lean_initialize_runtime_module();
    lean_object* r = initialize_evm__opt_EvmOpt_Web(1);
    if (!lean_io_result_is_ok(r)) return 1;
    lean_dec(r);
    lean_io_mark_end_initialization();
    return 0;
}

EMSCRIPTEN_KEEPALIVE char* web_blocks(const char* input) {
    return take(evmopt_blocks(lean_mk_string(input)));
}

EMSCRIPTEN_KEEPALIVE char* web_optimize_block(const char* fork, const char* block) {
    return take(evmopt_optimize_block(lean_mk_string(fork), lean_mk_string(block)));
}

EMSCRIPTEN_KEEPALIVE char* web_rebuild(const char* input, const char* results) {
    return take(evmopt_rebuild(lean_mk_string(input), lean_mk_string(results)));
}

EMSCRIPTEN_KEEPALIVE char* web_retsize(const char* fork, const char* code, const char* k, const char* low, const char* calls) {
    return take(evmopt_retsize(lean_mk_string(fork), lean_mk_string(code), lean_mk_string(k),
                               lean_mk_string(low), lean_mk_string(calls)));
}
